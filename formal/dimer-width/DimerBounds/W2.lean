import DimerBounds.Table

/- Generated with generate.py. The kernel checks every integer. -/
noncomputable section
namespace DimerStrip

def M2 : Table := fun i j =>
  let packed : ℕ := match i with
    | 0 => 0x9
    | 1 => 0x4
    | 2 => 0x2
    | 3 => 0x1
    | _ => 0
  (packed >>> (j * 1)) % 2

def R2 : Table := fun i j =>
  let packed : ℕ := match i with
    | 0 => 0x1
    | 1 => 0x1000001
    | 2 => 0x1000002
    | 3 => 0x2000003
    | 4 => 0x3000005
    | 5 => 0x5000008
    | 6 => 0x800000d
    | 7 => 0xd000015
    | 8 => 0x15000022
    | 9 => 0x22000037
    | 10 => 0x37000059
    | 11 => 0x59000090
    | 12 => 0x900000e9
    | _ => 0
  (packed >>> (j * 8)) % 256

def P2 : Table := fun i j =>
  let packed : ℕ := match i with
    | 0 => 0x110071
    | 1 => 0xb100
    | 2 => 0x30011
    | _ => 0
  (packed >>> (j * 8)) % 256

def N2 : Table := fun i j =>
  let packed : ℕ := match i with
    | 0 => 0x8500
    | 1 => 0x170085
    | 2 => 0x1700
    | _ => 0
  (packed >>> (j * 8)) % 256

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem width2_matrix : validMatrix 2 M2 = true := by decide +kernel
theorem width2_rows : validRows 2 (4*3) M2 R2 = true := by decide +kernel
theorem width2_inverse : validInverse 3 6 R2 P2 N2 = true := by decide +kernel

theorem width2_generic : GenericBound 2 3 :=
  verified_bound width2_matrix width2_rows (by decide : 0 < 6) width2_inverse

end DimerStrip
