import Mathlib
/- Adapted for a new eight-element example from Mapika's MO 507196 proof
   via the local Goh.lean and Nine.lean. The proof of the block union calculation and
   the sumset argument are Mapika's. The family, witness and counts change.
   https://github.com/lefttosolve2/open-math-agents/blob/16b4f3dd8eadcd8ff0df84ca7a7b10417cd451c6/proofs/mo-507196.lean
   Apache 2.0, see LICENSE and NOTICE. Only the displayed instance is proved. -/
namespace LTS.Eight
open scoped Pointwise

/-- Multiples of a positive step in the half-open interval (lo, hi]. -/
structure Block where
  lo : ℕ
  hi : ℕ
  step : ℕ
  pos : 0 < step

def Block.elems (b : Block) : Finset ℕ :=
  (Finset.Ioc (b.lo / b.step) (b.hi / b.step)).image (· * b.step)

lemma Block.mem_elems {b : Block} {x : ℕ} :
    x ∈ b.elems ↔ b.lo < x ∧ x ≤ b.hi ∧ b.step ∣ x := by
  simp only [Block.elems, Finset.mem_image, Finset.mem_Ioc,
    Nat.div_lt_iff_lt_mul b.pos, Nat.le_div_iff_mul_le b.pos]
  constructor
  · rintro ⟨k, ⟨hlo, hhi⟩, rfl⟩
    exact ⟨hlo, hhi, dvd_mul_left _ _⟩
  · rintro ⟨hlo, hhi, k, rfl⟩
    exact ⟨k, by simpa [mul_comm] using And.intro hlo hhi, Nat.mul_comm ..⟩

def Block.size (b : Block) : ℕ := b.hi / b.step - b.lo / b.step

lemma Block.card_elems (b : Block) : b.elems.card = b.size := by
  rw [Block.elems, Finset.card_image_of_injective, Nat.card_Ioc]
  · rfl
  · intro i j h
    exact Nat.mul_left_cancel b.pos (by simpa [Nat.mul_comm] using h)

def Block.meet (b c : Block) : Block :=
  ⟨max b.lo c.lo, min b.hi c.hi, Nat.lcm b.step c.step, Nat.lcm_pos b.pos c.pos⟩

lemma Block.elems_meet (b c : Block) : (b.meet c).elems = b.elems ∩ c.elems := by
  ext x
  simp only [Block.mem_elems, Finset.mem_inter, Block.meet, max_lt_iff, le_min_iff,
    Nat.lcm_dvd_iff]
  tauto

def cover : List Block → Finset ℕ
  | [] => ∅
  | b :: bs => b.elems ∪ cover bs

lemma mem_cover {bs : List Block} {x : ℕ} :
    x ∈ cover bs ↔ ∃ b ∈ bs, x ∈ b.elems := by
  induction bs with
  | nil => simp [cover]
  | cons b bs ih => simp [cover, ih]

def countOverlap (w : Block) : List Block → ℕ
  | [] => 0
  | b :: bs => (w.meet b).size + countOverlap w bs - countOverlap (w.meet b) bs

lemma count_inter (w : Block) (bs : List Block) :
    (w.elems ∩ cover bs).card = countOverlap w bs := by
  induction bs generalizing w with
  | nil => simp [cover, countOverlap]
  | cons b bs ih =>
    rw [cover, Finset.inter_union_distrib_left, countOverlap,
      ← Block.card_elems, ← ih, ← ih, Block.elems_meet]
    have H := Finset.card_union_add_card_inter (w.elems ∩ b.elems) (w.elems ∩ cover bs)
    have E : (w.elems ∩ b.elems) ∩ (w.elems ∩ cover bs) =
        (w.elems ∩ b.elems) ∩ cover bs := by ext; simp; tauto
    rw [E] at H
    omega

def count : List Block → ℕ
  | [] => 0
  | b :: bs => b.size + count bs - countOverlap b bs

lemma count_cover (bs : List Block) : (cover bs).card = count bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [cover, count, ← Block.card_elems, ← ih, ← count_inter]
    have H := Finset.card_union_add_card_inter b.elems (cover bs)
    omega

def seed : Finset ℕ := {720, 1441, 2162, 2883, 3604, 4325, 5046, 5767}

def sumset (t : ℕ) : Finset ℕ :=
  (Finset.range (7*t+1)).image (fun k : ℕ => 720*t+721*k)

lemma mem_sumset {t y : ℕ} :
    y ∈ sumset t ↔ ∃ i ≤ 7*t, 720*t+721*i = y := by
  simp [sumset]

lemma seed_eq : seed = sumset 1 := by decide

lemma nsmul_seed (t : ℕ) : t • seed = sumset t := by
  induction t with
  | zero => rw [zero_nsmul]; decide
  | succ t ih =>
    rw [succ_nsmul, ih, seed_eq]
    ext y
    rw [Finset.mem_add, mem_sumset]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨i, hi, rfl⟩ := mem_sumset.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_sumset.mp hv
      exact ⟨i+j, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      let i := min k (7*t)
      let j := k-i
      have hi : i ≤ 7*t := min_le_right _ _
      have he : i ≤ k := min_le_left _ _
      have hj : j ≤ 7 := by dsimp [j,i]; omega
      exact ⟨_, mem_sumset.mpr ⟨i, hi, rfl⟩,
        _, mem_sumset.mpr ⟨j, by omega, rfl⟩, by dsimp [j]; omega⟩

noncomputable def realSet : Finset ℝ := seed.image (Nat.castRingHom ℝ)

lemma real_sumset (t : ℕ) :
    t • realSet = (sumset t).image (Nat.castRingHom ℝ) := by
  rw [← nsmul_seed, Finset.image_nsmul]
  rfl

lemma cast_card (t : ℕ) :
    ((t • realSet)*realSet).card = (sumset t * seed).card := by
  rw [real_sumset, realSet, ← Finset.image_mul, Finset.card_image_of_injective]
  exact Nat.cast_injective

def multipliers : List ℕ := [720, 1441, 2162, 2883, 3604, 4325, 5046, 5767]

def shift : ℕ := 4074106752770948360319600

lemma multiplier_pos {a : ℕ} (ha : a ∈ multipliers) : 0 < a := by
  simp only [multipliers, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h <;> omega

def interval (t a : ℕ) : Block where
  lo := t * (shift + 720 * a) - 1
  hi := t * (shift + 5767 * a)
  step := 721 * max a 1
  pos := Nat.mul_pos (by decide) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))

def blocks (t : ℕ) : List Block := multipliers.map (interval t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma before :
    count (blocks 981182868227980164) = 54890704451127972166 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma after :
    count (blocks 981182868227980165) = 54890704451127972159 := by
  decide +kernel

lemma mem_multipliers {a : ℕ} : a ∈ multipliers ↔ a ∈ seed := by
  simp [multipliers, seed]

lemma aligned {a : ℕ} (ha : a ∈ multipliers) :
    721*a ∣ shift + 720*a := by
  simp only [multipliers, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h <;> subst a <;> decide

lemma mem_block {t a x : ℕ} (ht : 0 < t) (ha : a ∈ multipliers) :
    x ∈ (interval t a).elems ↔
      ∃ k ≤ 7*t, x = shift*t + (720*t + 721*k)*a := by
  have hpos : 0 < a := multiplier_pos ha
  have hbasepos : 0 < t*(shift + 720*a) := by
    exact Nat.mul_pos ht (by unfold shift; positivity)
  have hdvd : 721*a ∣ t*(shift + 720*a) :=
    dvd_mul_of_dvd_right (aligned ha) t
  rw [Block.mem_elems]
  change (t*(shift + 720*a)-1 < x ∧ x ≤ t*(shift+5767*a) ∧ 721*max a 1 ∣ x) ↔ _
  rw [max_eq_left hpos]
  constructor
  · rintro ⟨hlo,hhi,hx⟩
    have hle : t*(shift+720*a) ≤ x := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_sub hx hdvd
    have hxk : x = t*(shift+720*a) + (721*a)*k := by omega
    refine ⟨k, ?_, ?_⟩
    · have hb : t*(shift+5767*a) = t*(shift+720*a) + (721*a)*(7*t) := by ring
      rw [hb, hxk] at hhi
      exact (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hhi) (by positivity))
    · rw [hxk]; ring
  · rintro ⟨k,hk,rfl⟩
    have he : shift*t+(720*t+721*k)*a = t*(shift+720*a)+(721*a)*k := by ring
    have hb : t*(shift+5767*a) = t*(shift+720*a)+(721*a)*(7*t) := by ring
    rw [he,hb]
    exact ⟨by omega, Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _,
      dvd_add hdvd (dvd_mul_right _ _)⟩

lemma translate (t : ℕ) (ht : 0 < t) :
    (sumset t * seed).card = (cover (blocks t)).card := by
  have hsets : (sumset t * seed).image (fun y => shift*t+y) =
      cover (blocks t) := by
    ext x
    rw [Finset.mem_image, mem_cover]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨s,hs,a,ha,rfl⟩ := Finset.mem_mul.mp hy
      obtain ⟨k,hk,rfl⟩ := mem_sumset.mp hs
      have hal := mem_multipliers.mpr ha
      exact ⟨interval t a, List.mem_map.mpr ⟨a,hal,rfl⟩,
        (mem_block ht hal).mpr ⟨k,hk,rfl⟩⟩
    · rintro ⟨b,hb,hx⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      obtain ⟨k,hk,rfl⟩ := (mem_block ht ha).mp hx
      exact ⟨_, Finset.mem_mul.mpr ⟨_, mem_sumset.mpr ⟨k,hk,rfl⟩,
        a,mem_multipliers.mp ha,rfl⟩, rfl⟩
  rw [← hsets, Finset.card_image_of_injective]
  exact fun _ _ h => Nat.add_left_cancel h

lemma cardinality (t : ℕ) (ht : 0 < t) :
    ((t • realSet) * realSet).card = count (blocks t) := by
  rw [cast_card, translate t ht, count_cover]

def h : ℕ := 981182868227980164

theorem eight : realSet.card = 8 := by
  rw [realSet, Finset.card_image_of_injective]
  decide
  exact Nat.cast_injective

theorem drop_seven :
    (((h+1) • realSet) * realSet).card + 7 = ((h • realSet) * realSet).card := by
  have f : ((h • realSet) * realSet).card = 54890704451127972166 :=
    (cardinality h (by decide)).trans before
  have g : (((h+1) • realSet) * realSet).card = 54890704451127972159 :=
    (cardinality (h+1) (by decide)).trans after
  omega

end LTS.Eight
