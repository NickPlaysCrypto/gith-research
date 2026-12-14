import DimerBounds.Table

/- Generated with generate.py. The kernel checks every integer. -/
noncomputable section
namespace DimerStrip

def M3 : Table := fun i j =>
  let packed : ℕ := match i with
    | 0 => 0x92
    | 1 => 0x41
    | 2 => 0x20
    | 3 => 0x10
    | 4 => 0x9
    | 5 => 0x4
    | 6 => 0x2
    | 7 => 0x1
    | _ => 0
  (packed >>> (j * 1)) % 2

def R3 : Table := fun i j =>
  let packed : ℕ := match i with
    | 0 => 0x1
    | 1 => 0x1000000001000000001000
    | 2 => 0x1000000001000000003
    | 3 => 0x3000000004000000004000
    | 4 => 0x400000000400000000b
    | 5 => 0xb00000000f00000000f000
    | 6 => 0xf00000000f000000029
    | 7 => 0x29000000038000000038000
    | 8 => 0x38000000038000000099
    | 9 => 0x990000000d10000000d1000
    | 10 => 0xd10000000d100000023b
    | 11 => 0x23b00000030c00000030c000
    | 12 => 0x30c00000030c000000853
    | _ => 0
  (packed >>> (j * 12)) % 4096

def P3 : Table := fun i j =>
  let packed : ℕ := match i with
    | 0 => 0xf400349
    | 1 => 0x224000
    | 2 => 0x140003d
    | _ => 0
  (packed >>> (j * 11)) % 2048

def N3 : Table := fun i j =>
  let packed : ℕ := match i with
    | 0 => 0xe3800
    | 1 => 0x4a0038e
    | 2 => 0x12800
    | _ => 0
  (packed >>> (j * 10)) % 1024

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem width3_matrix : validMatrix 3 M3 = true := by decide +kernel
theorem width3_rows : validRows 3 (4*3) M3 R3 = true := by decide +kernel
theorem width3_inverse : validInverse 3 32 R3 P3 N3 = true := by decide +kernel

theorem width3_generic : GenericBound 3 3 :=
  verified_bound width3_matrix width3_rows (by decide : 0 < 32) width3_inverse

end DimerStrip
