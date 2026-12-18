import Std

/-! Arithmetic behind two finite signed-product searches. The tail lemma is
only a degree bound. It does not certify a computation or a full power series. -/
namespace SignedTail

theorem three_fresh (d h i j k rest : Nat)
    (cap : h < 3*(d+1)) (hi : d < i) (hj : d < j) (hk : d < k) :
    h < i+j+k+rest := by omega

theorem minimum_block_cost (total largest omitted : Nat)
    (h : omitted ≤ largest) : total - largest ≤ total - omitted := by omega

theorem monotone_cost (total largest change : Nat) (h : largest ≤ total)
    (largest' : Nat) (h' : largest' ≤ largest+change) :
    total - largest ≤ (total+change) - largest' := by omega

end SignedTail

