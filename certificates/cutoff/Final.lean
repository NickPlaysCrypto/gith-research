import Path
namespace GroupCutoff.Strategy
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

abbrev Ticket := (ℕ × ℕ) × ℕ × List ℕ
def more : List Ticket := [((12, 32), 5, [25, 23, 21, 20]), ((20, 53), 9, [42, 40]), ((26, 69), 12, [55, 53]), ((29, 77), 13, [62, 60]), ((32, 85), 14, [69, 67]), ((35, 93), 15, [76, 74]), ((57, 152), 24, [126, 124]), ((70, 187), 30, [155, 153]), ((83, 222), 36, [184, 182]), ((106, 284), 45, [237, 235]), ((116, 311), 50, [259, 257]), ((126, 338), 54, [282, 280]), ((136, 365), 59, [304, 302]), ((146, 392), 63, [327, 325]), ((156, 419), 67, [350, 348]), ((166, 446), 71, [373, 371]), ((193, 519), 83, [434, 432]), ((203, 546), 86, [458, 456]), ((220, 592), 95, [495, 493]), ((230, 619), 98, [519, 517]), ((247, 665), 106, [557, 555]), ((264, 711), 114, [595, 593]), ((274, 738), 117, [619, 617]), ((291, 784), 124, [658, 656]), ((308, 830), 132, [696, 694]), ((325, 876), 139, [735, 733]), ((342, 922), 147, [773, 771]), ((359, 968), 154, [812, 810]), ((376, 1014), 161, [851, 849]), ((393, 1060), 168, [890, 888]), ((410, 1106), 175, [929, 927]), ((427, 1152), 182, [968, 966]), ((434, 1171), 187, [982, 980]), ((451, 1217), 194, [1021, 1019]), ((468, 1263), 200, [1061, 1059]), ((485, 1309), 207, [1100, 1098]), ((492, 1328), 213, [1113, 1111]), ((509, 1374), 218, [1154, 1152]), ((526, 1420), 224, [1194, 1192]), ((543, 1466), 231, [1233, 1231]), ((550, 1485), 236, [1247, 1245])]

theorem checked : (more.all fun r => pathOK r.1.1 r.1.2 r.2.1 r.2.2) = true := by
  decide +kernel

def openPairs := unresolved.filter fun x => !(more.map Prod.fst).contains x

theorem still_open : openPairs.length = 781 := by decide +kernel

theorem exact_270 (d n : ℕ) (hd : 0 < d) (hn : d < n) (hr : 10*n ≤ 27*d)
    (outside : (d,n) ∉ openPairs) : Exact d n := by
  by_cases p : (d,n) ∈ unresolved
  · have ok : (d,n) ∈ more.map Prod.fst := by
      by_contra neg
      apply outside
      exact List.mem_filter.mpr ⟨p,by simp [neg]⟩
    obtain ⟨⟨⟨a,b⟩,q,k⟩,hb,eq⟩ := List.mem_map.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact route (q := q) (ks := k) (List.all_eq_true.mp checked _ hb)
  · exact cutoff d n hd hn hr p
#print axioms exact_270
end GroupCutoff.Strategy
