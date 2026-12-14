import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# A common prefix of two signed lattice counts

The first coordinate has full width at the positive sign and the second at the
negative sign.  The tested congruences are 5b = a and 5b = 3a modulo p.
This is an integer counting result. Identification with curl multiplicities on
round lens spaces is a separate representation-theoretic step.
-/

namespace H1Methods.InverseSpectral.Lattice

open Finset

/-- First candidate frequency, the ceiling of (p+3)/4. -/
def cutoff (p : ℕ) : ℕ := (p + 6) / 4

/-- Spin weights with the prescribed parity in one of the two rectangles. -/
def rectangle (k : ℕ) (pos : Bool) : Finset (ℤ × ℤ) :=
  ((Icc (-(k : ℤ)) k) ×ˢ (Icc (-(k : ℤ)) k)).filter fun z =>
    z.1 % 2 = (k : ℤ) % 2 ∧ z.2 % 2 = (k : ℤ) % 2 ∧
    (if pos then 2 - (k : ℤ) ≤ z.2 ∧ z.2 ≤ (k : ℤ) - 2
     else 2 - (k : ℤ) ≤ z.1 ∧ z.1 ≤ (k : ℤ) - 2)

/-- The congruence is modulo p. Its even lift follows from the parity data. -/
def points (p k : ℕ) (pos : Bool) (d : ℤ) : Finset (ℤ × ℤ) :=
  (rectangle k pos).filter fun z => (p : ℤ) ∣ 5 * z.2 - d * z.1

/-- The two signed counts at a given frequency, positive first. -/
def signature (p k : ℕ) (d : ℤ) : ℕ × ℕ :=
  ((points p k true d).card, (points p k false d).card)

variable {p k : ℕ} {pos : Bool} {z : ℤ × ℤ}

/-- Odd modulus and even displacement force a multiple of twice the modulus. -/
theorem even_lift (hp : p % 2 = 1) {x : ℤ} (he : x % 2 = 0)
    (hd : (p : ℤ) ∣ x) : 2 * (p : ℤ) ∣ x := by
  obtain ⟨t, rfl⟩ := hd
  have hp' : (p : ℤ) % 2 = 1 := by omega
  rw [Int.mul_emod, hp', one_mul, Int.emod_emod] at he
  obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero he
  exact ⟨u, by rw [hu, mul_comm 2 (p : ℤ), mul_assoc]⟩

/-- A congruence in the open central band reduces to the exact zero line. -/
theorem band_zero (hp : p % 2 = 1) {x : ℤ} (he : x % 2 = 0)
    (hd : (p : ℤ) ∣ x) (hl : -(2 * (p : ℤ)) < x)
    (hu : x < 2 * (p : ℤ)) : x = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (even_lift hp he hd) (by omega)

theorem one_line (hp : p % 2 = 1) (hk : 6 * k < 2 * p + 2)
    (hz : z ∈ points p k pos 1) : 5 * z.2 - z.1 = 0 := by
  simp only [points, rectangle, mem_filter, mem_product, mem_Icc, one_mul] at hz
  obtain ⟨⟨_, _, _, _⟩, hd⟩ := hz
  apply band_zero hp _ hd <;> split_ifs at * <;> omega

theorem three_line (hp : p % 2 = 1) (hk : k < cutoff p)
    (hz : z ∈ points p k pos 3) : 5 * z.2 - 3 * z.1 = 0 := by
  unfold cutoff at hk
  simp only [points, rectangle, mem_filter, mem_product, mem_Icc] at hz
  obtain ⟨⟨_, _, _, _⟩, hd⟩ := hz
  apply band_zero hp _ hd <;> split_ifs at * <;> omega

/-- The central lines are paired by stretching the vertical coordinate. -/
def stretch (z : ℤ × ℤ) : ℤ × ℤ := (z.1, 3 * z.2)

theorem stretch_injective : Function.Injective stretch := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [stretch, Prod.mk.injEq] at h ⊢
  omega

theorem stretch_subset (hp : p % 2 = 1) (hk : 6 * k < 2 * p + 2) :
    (points p k pos 1).image stretch ⊆ points p k pos 3 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have h := one_line hp hk hx
  apply mem_filter.mpr
  constructor
  · have hbox := (mem_filter.mp hx).1
    simp only [rectangle, mem_filter, mem_product, mem_Icc, stretch] at hbox ⊢
    split_ifs at * <;> omega
  · simp only [stretch]
    rw [show 5 * (3 * x.2) - 3 * x.1 = 0 by omega]
    exact dvd_zero _

/-- Before the cutoff the second line has no other points. -/
theorem stretch_image (hp : p % 2 = 1) (hk : k < cutoff p) (pos : Bool) :
    (points p k pos 1).image stretch = points p k pos 3 := by
  apply Subset.antisymm (stretch_subset hp (by unfold cutoff at hk; omega))
  intro y hy
  have h := three_line hp hk hy
  have he : y.2 = 3 * (y.2 / 3) := by omega
  apply mem_image.mpr
  refine ⟨(y.1, y.2 / 3), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · have hbox := (mem_filter.mp hy).1
    simp only [rectangle, mem_filter, mem_product, mem_Icc] at hbox ⊢
    split_ifs at * <;> omega
  · simp only [one_mul]
    rw [show 5 * (y.2 / 3) - y.1 = 0 by omega]
    exact dvd_zero _
  · exact Prod.ext rfl he.symm

theorem card_image_stretch (s : Finset (ℤ × ℤ)) :
    (s.image stretch).card = s.card :=
  card_image_of_injOn stretch_injective.injOn

/-- At every frequency below the threshold both signed counts agree. -/
theorem prefix_collision (hp : p % 2 = 1) (hk : k < cutoff p) :
    signature p k 1 = signature p k 3 := by
  unfold signature
  rw [← stretch_image hp hk true, ← stretch_image hp hk false,
    card_image_stretch, card_image_stretch]

/-- Any point on the next parallel line makes the comparison strict. -/
theorem strict_of_extra (hp : p % 2 = 1) (hk : 6 * k < 2 * p + 2)
    (hz : z ∈ rectangle k pos) (he : 5 * z.2 - 3 * z.1 = 2 * (p : ℤ)) :
    (points p k pos 1).card < (points p k pos 3).card := by
  rw [← card_image_stretch (points p k pos 1)]
  apply card_lt_card
  refine ⟨stretch_subset hp hk, ?_⟩
  intro hrev
  have h3 : z ∈ points p k pos 3 :=
    mem_filter.mpr ⟨hz, by rw [he]; exact dvd_mul_left _ _⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (hrev h3)
  have h := one_line hp hk hx
  simp only [stretch] at he
  omega

/-- For p = 1 mod 4 the first extra corner is in the negative rectangle. -/
theorem negative_split (h : 13 ≤ p) (hp : p % 4 = 1) :
    (signature p (cutoff p) 1).2 < (signature p (cutoff p) 3).2 := by
  have hk : cutoff p = (p + 6) / 4 := rfl
  apply strict_of_extra (z := (2 - (cutoff p : ℤ), ↑(cutoff p)))
    (by omega) (by omega)
  · simp only [rectangle, mem_filter, mem_product, mem_Icc, Bool.false_eq_true, if_false, true_and]
    omega
  · omega

/-- For p = 3 mod 4 the first extra corner is in the positive rectangle. -/
theorem positive_split (h : 13 ≤ p) (hp : p % 4 = 3) :
    (signature p (cutoff p) 1).1 < (signature p (cutoff p) 3).1 := by
  have hk : cutoff p = (p + 6) / 4 := rfl
  apply strict_of_extra (z := (-(cutoff p : ℤ), (cutoff p : ℤ) - 2))
    (by omega) (by omega)
  · simp only [rectangle, mem_filter, mem_product, mem_Icc, if_true]
    omega
  · omega

/-- The first differing pair occurs exactly at the stated ceiling for every
odd modulus at least 13, independently of any interpretation of the counts. -/
theorem first_split (h : 13 ≤ p) (hp : p % 2 = 1) :
    (∀ j < cutoff p, signature p j 1 = signature p j 3) ∧
      signature p (cutoff p) 1 ≠ signature p (cutoff p) 3 := by
  refine ⟨fun _ hj => prefix_collision hp hj, ?_⟩
  intro he
  rcases show p % 4 = 1 ∨ p % 4 = 3 by omega with h1 | h3
  · exact (negative_split h h1).ne (congrArg Prod.snd he)
  · exact (positive_split h h3).ne (congrArg Prod.fst he)

/-- Exact observability threshold for the two selected prime-modulus counts. -/
theorem prime_prefix_iff (hp : Nat.Prime p) (h : 13 ≤ p) (K : ℕ) :
    (∀ j, 2 ≤ j → j ≤ K → signature p j 1 = signature p j 3) ↔ K < cutoff p := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨before, atK⟩ := first_split h hodd
  constructor
  · intro hpre
    by_contra! hge
    exact atK (hpre _ (by unfold cutoff; omega) hge)
  · exact fun hlt _ _ hj => before _ (lt_of_le_of_lt hj hlt)

/-- Spin congruence for an integral representative of a lens parameter. -/
def spinPoints (p k : ℕ) (pos : Bool) (s : ℤ) : Finset (ℤ × ℤ) :=
  (rectangle k pos).filter fun z =>
    2 * (p : ℤ) ∣ (1 + s) * z.1 + (1 - s) * z.2

def spinSignature (p k : ℕ) (s : ℤ) : ℕ × ℕ :=
  ((spinPoints p k true s).card, (spinPoints p k false s).card)

/-- In a parity rectangle, an odd modulus imposes the full spin condition. -/
theorem spin_mod (hp : p % 2 = 1) (hz : z ∈ rectangle k pos) (s : ℤ) :
    2 * (p : ℤ) ∣ (1 + s) * z.1 + (1 - s) * z.2 ↔
        (p : ℤ) ∣ (1 + s) * z.1 + (1 - s) * z.2 := by
  refine ⟨fun hd => dvd_trans (dvd_mul_left _ _) hd, even_lift hp ?_⟩
  have hpar := (mem_filter.mp hz).2
  have he : (z.1 - z.2) % 2 = 0 := by omega
  rw [show (1 + s) * z.1 + (1 - s) * z.2 = z.1 + z.2 + s * (z.1 - z.2) by ring]
  rw [Int.add_emod, Int.mul_emod s, he, mul_zero]
  omega

/-- The parameter (p-3)/2 is a representative of -3/2 modulo odd p. -/
theorem spin_one (hp : p % 2 = 1) (k : ℕ) (pos : Bool) :
    spinPoints p k pos (((p : ℤ) - 3) / 2) = points p k pos 1 := by
  let s := ((p : ℤ) - 3) / 2
  have hs : 2 * s = (p : ℤ) - 3 := by unfold s; omega
  ext x
  simp only [spinPoints, points, mem_filter, one_mul]
  refine and_congr_right fun hx => ?_
  rw [spin_mod hp hx]
  let w := (1 + s) * x.1 + (1 - s) * x.2
  have hw : 2 * w = 5 * x.2 - x.1 + (p : ℤ) * (x.1 - x.2) := by
    calc
      2 * w = 2 * (x.1 + x.2) + (2 * s) * (x.1 - x.2) := by unfold w; ring
      _ = _ := by rw [hs]; ring
  have hmult : (p : ℤ) ∣ (p : ℤ) * (x.1 - x.2) := dvd_mul_right _ _
  constructor
  · intro hd
    have h2 : (p : ℤ) ∣ 2 * w := dvd_mul_of_dvd_right hd 2
    rw [hw] at h2
    exact (Int.dvd_add_left hmult).mp h2
  · intro hd
    have h2 : (p : ℤ) ∣ 2 * w := by rw [hw]; exact Int.dvd_add hd hmult
    obtain ⟨t, ht⟩ := even_lift hp (show (2 * w) % 2 = 0 by omega) h2
    rw [mul_assoc] at ht
    exact ⟨t, show w = (p : ℤ) * t by omega⟩

theorem spin_three (hp : p % 2 = 1) (k : ℕ) (pos : Bool) :
    spinPoints p k pos (-4) = points p k pos 3 := by
  ext x
  simp only [spinPoints, points, mem_filter]
  refine and_congr_right fun hx => ?_
  rw [spin_mod hp hx]
  rw [show (1 + (-4 : ℤ)) * x.1 + (1 - (-4 : ℤ)) * x.2 = 5 * x.2 - 3 * x.1 by ring]

/-- A prefix distinguishes these two spin signatures exactly when it reaches
the cutoff. This does not assert sufficiency for all pairs of parameters. -/
theorem spin_prefix_iff (hp : Nat.Prime p) (h : 13 ≤ p) (K : ℕ) :
    (∀ j, 2 ≤ j → j ≤ K →
      spinSignature p j (((p : ℤ) - 3) / 2) = spinSignature p j (-4)) ↔ K < cutoff p := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  simpa only [spinSignature, spin_one hodd, spin_three hodd, signature] using prime_prefix_iff hp h K

end H1Methods.InverseSpectral.Lattice
