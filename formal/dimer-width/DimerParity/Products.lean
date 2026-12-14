import DimerParity.Separation

/-!
Flipping at most one sign from either constant choice supplies 2d+1
representatives at each new level d. Products with the previous level are
injective since taking the Frobenius ratio cancels every previous factor.
-/
open Finset Function
open scoped Pointwise Classical
noncomputable section
namespace DimerStrip.Parity
variable {K : Type} [Field K] [CharP K 2] {i d : ℕ} {t b : K}

omit [CharP K 2] in
theorem choices_inv (h : b ∈ choices t) : b⁻¹ ∈ choices t :=
  ⟨inv_ne_zero h.1, by rw [inv_inv, add_comm, h.2]⟩

theorem choices_F (h : b ∈ choices t) (j : ℕ) : F j b ∈ choices (F j t) :=
  ⟨(map_ne_zero _).mpr h.1, by rw [← map_inv₀, ← map_add, h.2]⟩

theorem telescoping (b : K) (d : ℕ) : b * (∏ j ∈ range d, F j b) = F d b := by
  induction d with
  | zero => simp
  | succ d ih => rw [prod_range_succ, ← mul_assoc, ih, Fnext, sq]

theorem signed_pick (ht : F (3^i*3) t = t) (hs : F (3^i) t ≠ t)
    (hc : b ∈ choices t) (hb : F (3^i*3) b = b) (j : Index (3^i*3)) :
    pick (b^2) j ∈ signs ((range (3^i*3)).image (fun k => F k t)) := by
  let d := 3^i*3
  rw [signs, prod_image (distinct ht hs), Set.mem_finsetProd]
  have htot : (∏ k ∈ range d, F k b) = 1 := by
    apply mul_left_cancel₀ hc.1
    rw [telescoping, mul_one, hb]
  rcases j with _|⟨a,j⟩
  · exact ⟨fun k => F k b, fun {_} _ => choices_F hc _, htot⟩
  have flip (x : K) (hx : x ∈ choices t) (htotx : (∏ k ∈ range d, F k x) = 1) :
      ∃ f : ℕ → K, (∀ {k}, k ∈ range d → f k ∈ choices (F k t)) ∧
        (∏ k ∈ range d, f k) = ((F j.val x)⁻¹)^2 := by
    let f (k : ℕ) := F k x * (if k = j.val then ((F k x)⁻¹)^2 else 1)
    refine ⟨f, ?_, ?_⟩
    · intro k _
      have hh := choices_F hx k
      by_cases he : k = j.val
      · simp only [f, if_pos he, sq, ← mul_assoc, mul_inv_cancel₀ hh.1, one_mul]
        exact choices_inv hh
      simpa [f, he] using hh
    · simp only [f, prod_mul_distrib, htotx, one_mul, prod_ite_eq', mem_range,
        show j.val < d from j.isLt, if_true]
  cases a
  · have he : (∏ k ∈ range d, F k b⁻¹) = 1 := by
      simp only [map_inv₀, prod_inv_distrib, htot, inv_one]
    obtain ⟨f,hf,fp⟩ := flip _ (choices_inv hc) he
    exact ⟨f,hf, by simpa [map_inv₀, pick] using fp⟩
  · obtain ⟨f,hf,fp⟩ := flip _ hc htot
    exact ⟨f,hf, by simpa [pick, inv_pow] using fp⟩

theorem ratio_inj {x : K} (hn : x ≠ 0) (hd : F (3^i*3) x = x)
    (hs : F (3^i) x ≠ x) :
    Injective (pick (d := 3^i*3) (F (3^i) x / x)) := by
  apply pick_inj (div_ne_zero ((map_ne_zero _).mpr hn) hn) _ (ratio_new hn hd hs)
  rw [map_div₀, ← Fadd, add_comm, Fadd, hd]

theorem grow {x : K} (hn : x ≠ 0) (hd : F (3^i*3) x = x) (hs : F (3^i) x ≠ x)
    (G : Finset K) (hnG : ∀ g ∈ G, g ≠ 0) (hg : ∀ g ∈ G, F (3^i) g = g) :
    Injective (fun p : G × Index (3^i*3) => p.1.val * pick x p.2) := by
  rintro ⟨⟨a,ha⟩,j⟩ ⟨⟨b,hb⟩,k⟩ he
  change a * pick x j = b * pick x k at he
  have eq (y : K) (h : y ∈ G) (m : Index (3^i*3)) :
      F (3^i) (y * pick x m) / (y * pick x m) = pick (F (3^i) x / x) m := by
    rw [map_mul, hg y h, mul_div_mul_left _ _ (hnG _ h), pick_ratio]
  have hj : j = k := ratio_inj hn hd hs (by rw [← eq _ ha, ← eq _ hb, he])
  subst k
  have heq := mul_right_cancel₀ (pick_ne hn j) he
  subst b
  rfl

def count (k : ℕ) := ∏ i ∈ range k, (2*3^(i+1)+1)

theorem build [IsAlgClosed K] {w : ℕ} [NeZero w] (k : ℕ) (hw : 3^(k+1) ∣ w+1) :
    ∃ s G : Finset K, (∀ t ∈ s, mode w t ∧ t ≠ 0 ∧ F (3^k) t = t) ∧
      (∀ g ∈ G, g ∈ signs s ∧ g ≠ 0 ∧ F (3^k) g = g) ∧ G.card = count k := by
  induction k with
  | zero => exact ⟨∅,{1},by simp, by simp [signs],by simp [count]⟩
  | succ i ih =>
    obtain ⟨s,G,hS,hG,hc⟩ := ih ((pow_dvd_pow 3 (Nat.le_succ _)).trans hw)
    obtain ⟨t,b,ht,hd,hb,hbd,hm⟩ := orbit_data (K := K) (i := i) hw
    let R := (range (3^i*3)).image (fun k => F k t)
    have hr (x) (hx : x ∈ R) : mode w x ∧ F (3^i) x ≠ x ∧ F (3^i*3) x = x := by
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      exact ⟨hm k, not_fixed ht k, by rw [← Fadd, add_comm, Fadd, hd]⟩
    have dis : Disjoint s R := disjoint_left.mpr fun {x} hx hy => (hr x hy).2.1 ((hS x hx).2.2)
    have hn : b^2 ≠ 0 := pow_ne_zero _ hb.1
    have hd2 : F (3^i*3) (b^2) = b^2 := by rw [map_pow,hbd]
    have hs2 : F (3^i) (b^2) ≠ b^2 := by
      rw [map_pow]
      intro e
      have hh : F (3^i) b = b := frobenius_inj K 2 e
      apply ht
      rw [← hb.2, map_add, map_inv₀, hh]
    let f := fun a : G × Index (3^i*3) => a.1.val * pick (b^2) a.2
    refine ⟨s ∪ R, univ.image f, ?_, ?_, ?_⟩
    · intro x hx
      rw [pow_succ]
      rcases mem_union.mp hx with ha | ha
      · obtain ⟨hm', hx', hf⟩ := hS _ ha
        exact ⟨hm', hx', fixed_mul hf _⟩
      obtain ⟨hm', hx', hf⟩ := hr _ ha
      exact ⟨hm', fun e => hx' (by rw [e,map_zero]), hf⟩
    · intro x hx
      obtain ⟨⟨⟨g,hg⟩,j⟩,_,rfl⟩ := mem_image.mp hx
      obtain ⟨h1,h2,h3⟩ := hG g hg
      refine ⟨?_,mul_ne_zero h2 (pick_ne hn j),?_⟩
      · rw [signs, prod_union dis]
        exact Set.mem_mul.mpr ⟨g,h1,_,signed_pick hd ht hb hbd j,rfl⟩
      · change F (3^(i+1)) (g * pick (b^2) j) = g * pick (b^2) j
        rw [pow_succ, map_mul, fixed_mul h3, pick_fixed hd2]
    · have hi : Injective f := grow hn hd2 hs2 G (fun g h => (hG g h).2.1)
        (fun g h => (hG g h).2.2)
      rw [card_image_of_injective _ hi, card_univ, Fintype.card_prod, Fintype.card_coe, hc]
      simp only [Index, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        count, prod_range_succ, pow_succ]

end DimerStrip.Parity
