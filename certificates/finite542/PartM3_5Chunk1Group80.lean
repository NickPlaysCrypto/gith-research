import PartM3_5Chunk1

open Finset
namespace OMA.Finite542Modular

set_option maxRecDepth 25000 in
theorem ok_M3_5_1_80 : mod3AnchorOkFast cert_M3_5 20939398279344277032 2589888074535000 cached_M3_5 99671 278 = true := by decide +kernel

set_option maxRecDepth 25000 in
theorem ok_M3_5_1_81 : mod3AnchorOkFast cert_M3_5 20939398279344277032 2589888074535000 cached_M3_5 99950 50 = true := by decide +kernel

end OMA.Finite542Modular
