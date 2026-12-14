import Four
open Finset
namespace GroupCutoff.Strategy.Global
variable {n d h q : ℕ} {U A B : Items n} {cs : Finset (Items n)} {ps : List (Items n)}

/-- An unrestricted layer of at least m sites is too large. In a step,
the positive child's capacity forces the negative child above a threshold. -/
inductive LayerFail (d : ℕ) : ℕ → ℕ → Prop where
  | count {m h : ℕ} (over : 2^h < m.choose d) : LayerFail d m h
  | step {m h k : ℕ} (gap : 2^h + k.choose d < m.choose d)
      (tail : LayerFail d (k+1) h) : LayerFail d m (h+1)

theorem layer_fail {m : ℕ} (pf : LayerFail d m h)
    (live : m ≤ U.card) (ok : feasible U d h []) : False := by
  induction pf generalizing U with
  | count over =>
    have b := capacity_history ok
    rw [family,card_powersetCard] at b
    exact over.not_ge ((Nat.choose_le_choose _ live).trans b)
  | @step m h k gap _ ih =>
    obtain ⟨Q,no,yes⟩ := branch_history ok
    have b := capacity_history yes
    rw [count_hit,family,family,card_powersetCard,card_powersetCard] at b
    apply ih _ no
    by_contra! small
    have := Nat.choose_le_choose d (show (U \ Q).card ≤ k by omega)
    have := Nat.choose_le_choose d live
    omega

theorem color_fail (au : A ⊆ U) (val : Classes (U \ A) cs)
    (hit : paints cs (keepRows A ps)) (eq : decCost cs = q)
    (small : A.card+q ≤ d)
    (pf : LayerFail (d-(A.card+q)) (U.card-(A.card+q)) (h-q))
    (sol : feasible U d h ps) : False := by
  obtain ⟨V,_,sz,ok⟩ := color_extract val hit (by omega) (preset au (by omega) sol)
  rw [eq,Nat.sub_sub] at ok
  have := card_sdiff_add_card_eq_card au
  exact layer_fail pf (by omega) ok

/-- Historical graph all[4989], stated on the actual family of sets. -/
theorem twelve_triple (sz : U.card = 12) (tr : (U ∩ B).card = 3)
    (ok : feasible U 4 9 [B]) : False := by
  have hi := wide_bound (U := U) (a := 1) (d := 4)
    (ps := [B]) (by simp [tr]) (by simp) (by decide) (by omega) (three_row n) ok
  omega

end GroupCutoff.Strategy.Global
