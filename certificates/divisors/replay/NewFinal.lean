module
public import Cover
import CycleBlock
import Coverage
import Factor
import Rest0
import Rest1
import Rest2
import Rest3
import Rest4
import Rest5
import Rest6
import Rest7
import Rest8
import Rest9
import Rest10
import Rest11
import Rest12
import Rest13
import Rest14
import Rest15
import Rest16
import Rest17
import Rest18
import Rest19
import Rest20
import Rest21
import Rest22
import Rest23
import Rest24
import Rest25
import Rest26
import Rest27
namespace Sun.Compact
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
public theorem leftover : Safe residual :=
  repack (combine (combine (combine (combine cycles
  (combine rem0
  rem1))
  (combine (combine rem2
  rem3)
  (combine rem4
  rem5)))
  (combine (combine rem6
  (combine rem7
  rem8))
  (combine (combine rem9
  rem10)
  (combine rem11
  rem12))))
  (combine (combine (combine rem13
  (combine rem14
  rem15))
  (combine (combine rem16
  rem17)
  (combine rem18
  rem19)))
  (combine (combine (combine rem20
  rem21)
  (combine rem22
  rem23))
  (combine (combine rem24
  rem25)
  (combine rem26
  rem27))))) (by decide +kernel)
public theorem counterexample :
    ¬ (∀ n : ℕ, 10 < n → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      4 * Nat.totient k + Nat.totient m = 4 * e ∧ (2 ^ e - 5).Prime) :=
  conclude (reduction leftover) allSplits
#print axioms leftover
#print axioms counterexample
end Sun.Compact
