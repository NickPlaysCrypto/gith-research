import Core5

open Finset
namespace OMA.Finite542Modular

theorem stepM3 (C : PCert) (u v : ℕ) (dcs : List (ℕ × ℕ × ℤ)) {N d s N' s' k hi : ℕ}
    (hd : s &&& 1023 = d) (hn : N + d + 1 = N') (hs : s >>> 10 = s')
    (ok : mod3AnchorOkFast C u v dcs N d = true) (rest : mod3ChainLoopGo C u v dcs k N' s' = (hi,true)) :
    mod3ChainLoopGo C u v dcs (k+1) N s = (hi,true) := by
  simp only [mod3ChainLoopGo, hd, ok, if_true, hn, hs, rest]

theorem stepM2 (C : PCert) (u : ℕ) (dcs : List (ℕ × ℕ × ℤ)) (items : List (ℕ × ℕ × List (ℕ × ℕ × ℤ))) {N d s N' s' k hi : ℕ}
    (hd : s &&& 1023 = d) (hn : N + d + 1 = N') (hs : s >>> 10 = s')
    (ok : mod2ConcAnchorOkFast C u N d dcs items = true) (rest : mod2ConcChainLoopGo C u dcs items k N' s' = (hi,true)) :
    mod2ConcChainLoopGo C u dcs items (k+1) N s = (hi,true) := by
  simp only [mod2ConcChainLoopGo, hd, ok, if_true, hn, hs, rest]

end OMA.Finite542Modular
