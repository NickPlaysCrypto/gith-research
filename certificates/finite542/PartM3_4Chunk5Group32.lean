import PartM3_4Chunk5

open Finset
namespace OMA.Finite542Modular

set_option maxRecDepth 25000 in
theorem ok_M3_4_5_32 : mod3AnchorOkFast cert_M3_4 20934375907616201036 4165620498228519 cached_M3_4 62146 177 = true := by decide +kernel

set_option maxRecDepth 25000 in
theorem ok_M3_4_5_33 : mod3AnchorOkFast cert_M3_4 20934375907616201036 4165620498228519 cached_M3_4 62324 176 = true := by decide +kernel

end OMA.Finite542Modular
