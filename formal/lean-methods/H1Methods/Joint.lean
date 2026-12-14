import H1Methods.WittEnergy
import H1Methods.Marking
import H1Methods.MixedDescent
import H1Methods.Comparison

/-! Two compositions for consumers. They work over the named finite data,
independently of the existence or density of arithmetic families. -/
namespace H1Methods.Joint

open Polynomial

/-- Use a separate energy budget on each factor. Marking rules out other
splittings at degree i+j, so the two gains add even if the *unmarked*
coefficient has valuation zero. The gains use truncated natural subtraction. -/
theorem marked_witt {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R]
    [CharP R p] [CommSemiring A] (φ : A →+* R) (x u v : WittVector p R)
    (P Q : MvPolynomial ℕ A) (f g : R[X]) (i j e r D E D' E' : ℕ)
    (hp : f.coeff i = MvPolynomial.eval₂Hom φ (x ^ e * u).coeff P)
    (hq : g.coeff j = MvPolynomial.eval₂Hom φ (x ^ r * v).coeff Q)
    (hd : ∀ m ∈ P.support, D ≤ m.weight (fun l => p ^ l))
    (hc : ∀ m ∈ P.support, m.weight (fun l => l * p ^ l) ≤ E)
    (hd' : ∀ m ∈ Q.support, D' ≤ m.weight (fun l => p ^ l))
    (hc' : ∀ m ∈ Q.support, m.weight (fun l => l * p ^ l) ≤ E') :
    x.coeff 0 ^ ((e * D - E) + (r * D' - E')) ∣
      ((Marking.mark f * g.map C).coeff (i + j)).coeff i := by
  apply Marking.isolate_dvd
  · rw [hp]
    exact WittEnergy.eval_pow_mul_dvd φ x u P e D E hd hc
  · rw [hq]
    exact WittEnergy.eval_pow_mul_dvd φ x v Q r D' E' hd' hc'

/-- Feed injections of signed objects straight into the rank switch. A single
common eligible index is selected, with small *total* loss in each of the
optional tests. Their sum there is bounded by the same occupancy budget. -/
theorem sparse_fiber {ι κ : Type*} (s t : Finset ι) (tests : Finset κ)
    (m r w : ι → ℕ) {M : ℕ} (hM : 0 < M)
    (hsub : t ⊆ s) (ht : t.Nonempty) (hcap : ∀ i ∈ t, m i ≤ M)
    (classes : ∀ i ∈ t, ∃ f : Fin (m i) × Bool → Fin (3 ^ r i),
      Function.Injective f ∧ ∃ z, ∀ a, f a ≠ z)
    (hbudget : ∀ i ∈ t, 2 ^ r i ≤ w i)
    (hbase : ∀ i ∈ s, i ∉ t → 1 ≤ w i)
    (havg : ∑ i ∈ s, w i ≤ 3 * s.card) (hdens : s.card ≤ 2 * t.card)
    (loss : ι → κ → ℝ) (hn : ∀ i ∈ t, ∀ j ∈ tests, 0 ≤ loss i j)
    (bounded : ∀ i ∈ t, ∑ j ∈ tests, loss i j ≤ (m i : ℝ) / M) :
    ∃ i ∈ t, (m i : ℝ) / M ≤ 4 / ((1 + 2 * (M : ℝ)) ^ (Real.log 2 / Real.log 3) - 1) ∧
      ∀ j ∈ tests, loss i j ≤ 4 / ((1 + 2 * (M : ℝ)) ^ (Real.log 2 / Real.log 3) - 1) := by
  have hcount : ∀ i ∈ t, 1 + 2 * m i ≤ 3 ^ r i := by
    intro i hi
    obtain ⟨f, hf, z, hz⟩ := classes i hi
    simpa using MixedDescent.signed_count (r := r i) f hf z hz (by simp)
  have h := MixedDescent.mixed_descent m r w hM hsub ht hcap hcount hbudget hbase havg hdens
  have hp : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht
  let W : ι → ℝ := fun _ => (t.card : ℝ)⁻¹
  have hw : ∀ i ∈ t, 0 ≤ W i := fun _ _ => (inv_pos.mpr hp).le
  have hmass : ∑ i ∈ t, W i = 1 := by
    rw [show W = fun _ => (t.card : ℝ)⁻¹ from rfl, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hp.ne']
  rw [div_eq_inv_mul, Finset.mul_sum] at h
  have hs := Comparison.simultaneous_choice t ({()} : Finset Unit) W
    (fun i _ => (m i : ℝ) / M) _ hw hmass (by intros; positivity)
    (by simpa only [Finset.sum_singleton] using h :
      ∑ i ∈ t, W i * ∑ _ ∈ ({()} : Finset Unit), (m i : ℝ) / M ≤
        4 / ((1 + 2 * (M : ℝ)) ^ (Real.log 2 / Real.log 3) - 1))
  obtain ⟨i, hi, _, hi'⟩ := hs
  have small := hi' () (Finset.mem_singleton_self ())
  exact ⟨i, hi, small, fun j hj =>
    (Finset.single_le_sum (hn i hi) hj).trans ((bounded i hi).trans small)⟩

end H1Methods.Joint
