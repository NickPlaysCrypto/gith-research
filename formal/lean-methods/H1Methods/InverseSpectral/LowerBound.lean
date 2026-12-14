import H1Methods.InverseSpectral.Lattice

/-!
# Necessary frequency window for prime order

A prefix separates parameters if equality of all its paired counts forces
equality or inversion modulo the given prime. Work entirely with integer
weights. No spectral formula or geometric classification is assumed.
-/

namespace H1Methods.InverseSpectral.LowerBound

open H1Methods.InverseSpectral.Lattice

/-- For a prime modulus the admissible residues are the nonzero ones.
The two accepted outcomes are s = t and s * t = 1 modulo p. -/
def Separates (p K : ℕ) : Prop :=
  ∀ s t : ℤ, ¬(p : ℤ) ∣ s → ¬(p : ℤ) ∣ t →
    (∀ j, 2 ≤ j → j ≤ K → spinSignature p j s = spinSignature p j t) →
    (p : ℤ) ∣ s - t ∨ (p : ℤ) ∣ s * t - 1

variable {p K : ℕ}

/-- Both residues are admissible and they remain distinct modulo inversion.
The inverse test reduces to divisibility of 5 by p. -/
theorem distinct_witnesses (h : 7 ≤ p) (hp : p % 2 = 1) :
    let s := ((p : ℤ) - 3) / 2
    ¬(p : ℤ) ∣ s ∧ ¬(p : ℤ) ∣ (-4 : ℤ) ∧
      ¬(p : ℤ) ∣ s - (-4) ∧ ¬(p : ℤ) ∣ s * (-4) - 1 := by
  have small : ∀ x : ℤ, x ≠ 0 → x.natAbs < (p : ℤ).natAbs → ¬(p : ℤ) ∣ x :=
    fun _ hn hb hd => hn (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hb)
  dsimp
  refine ⟨small _ (by omega) (by omega), small _ (by omega) (by omega),
    small _ (by omega) (by omega), ?_⟩
  intro hd
  have hf := Int.dvd_add hd (dvd_mul_left (p : ℤ) 2)
  exact small _ (by omega) (by omega) hf

/-- For each prime order starting at five there are two admissible,
inequivalent parameters with this *exact* first distinguishing index. -/
theorem sharp_witness (hp : Nat.Prime p) (h : 5 ≤ p) :
    ∃ s t : ℤ, ¬(p : ℤ) ∣ s ∧ ¬(p : ℤ) ∣ t ∧
      ¬(p : ℤ) ∣ s - t ∧ ¬(p : ℤ) ∣ s * t - 1 ∧
      (∀ j, 2 ≤ j → j < cutoff p → spinSignature p j s = spinSignature p j t) ∧
      spinSignature p (cutoff p) s ≠ spinSignature p (cutoff p) t := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  by_cases hf : p = 5
  · subst p
    exact ⟨1, 2, by decide, by decide, by decide, by decide,
      fun _ _ hj => by unfold cutoff at hj; omega, by decide +kernel⟩
  obtain ⟨hs, ht, hne, hni⟩ := distinct_witnesses (by omega) ho
  refine ⟨_, _, hs, ht, hne, hni, ?_, ?_⟩
  · intro j _ hj
    simpa only [spinSignature, spin_one ho, spin_three ho, signature] using
      prefix_collision ho hj
  by_cases hbig : 13 ≤ p
  · simpa only [spinSignature, spin_one ho, spin_three ho, signature] using (first_split hbig ho).2
  have h9 : p ≠ 9 := by intro h9; subst p; exact (by decide : ¬Nat.Prime 9) hp
  rcases show p = 7 ∨ p = 11 by omega with hp7 | hp11
  · subst p; decide +kernel
  · subst p; decide +kernel

/-- Any successful paired observation scheme using only frequencies from
2 to K requires K at least ceil((p+3)/4). -/
theorem necessary (hp : Nat.Prime p) (h : 5 ≤ p) (hsep : Separates p K) :
    cutoff p ≤ K := by
  obtain ⟨s,t,hs,ht,hne,hni,hpre,_⟩ := sharp_witness hp h
  by_contra! hk
  exact (hsep s t hs ht (fun j hj hj' => hpre j hj (lt_of_le_of_lt hj' hk))).elim hne hni

end H1Methods.InverseSpectral.LowerBound
