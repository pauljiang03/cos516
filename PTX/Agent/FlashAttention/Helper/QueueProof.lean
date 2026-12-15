import Agent.FlashAttention.Helper.Queue
--- AGENT
namespace FA
open Instr TA
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
variable {c : Ctx} {a : Nat} {s : State}
theorem za (x : BitVec 32) : x+0 = x := BitVec.add_zero x
theorem az (x : BitVec 32) : 0+x = x := BitVec.zero_add x
def cpSites : List Nat := [159, 161, 163, 165, 167, 169, 171, 173, 176, 178, 180, 182, 184, 186, 188, 190, 237, 239, 241, 243, 245, 247, 249, 251, 254, 256, 258, 260, 262, 264, 266, 268, 1615, 1617, 1619, 1621, 1623, 1625, 1627, 1629, 1632, 1634, 1636, 1638, 1640, 1642, 1644, 1646]
def cpCheck (a : Nat) (i : Instr) := match i with
  | .cp_async_cg_shared_global _ _ _ => cpSites.contains a
  | .guard _ (.bra _) | .guard_not _ (.bra _) => true
  | .guard _ _ | .guard_not _ _ => false
  | _ => true
theorem cpCheckAll : allIdx cpCheck 0 flashAttention = true := by decide +kernel
theorem getcp {i : Instr} (h : flashAttention[a]? = some i) : cpCheck a i = true := by
  simpa using allIdx_get _ _ cpCheckAll a i h

theorem guardOK {i : Instr} (h : flashAttention[a]? = some i) (p : PredReg) (k : Instr)
    (hh : i = Instr.guard p k ∨ i = guard_not p k) : ∃ l, k = bra l := by
  have := getcp h
  rcases hh with rfl|rfl <;> cases k <;> simp [cpCheck] at *

theorem k159 : flashAttention[159]? = some (cp_async_cg_shared_global ⟨⟨17⟩, 0⟩ ⟨⟨16⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest159 (r : Reach c 159 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[159]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 159 (idx 159 s)) := by
  rw [k159] at hk
  cases hk
  simp only [Addr.read,r157 r (by decide) l]
  change (u157 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l)  = _
  rw [az];exact (za _).symm
theorem k161 : flashAttention[161]? = some (cp_async_cg_shared_global ⟨⟨127⟩, 0⟩ ⟨⟨17⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest161 (r : Reach c 161 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[161]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 161 (idx 161 s)) := by
  rw [k161] at hk
  cases hk
  simp only [Addr.read,r160 r (by decide) l]
  change (u160 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 2048 = _
  rw [az];rfl
theorem k163 : flashAttention[163]? = some (cp_async_cg_shared_global ⟨⟨128⟩, 0⟩ ⟨⟨18⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest163 (r : Reach c 163 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[163]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 163 (idx 163 s)) := by
  rw [k163] at hk
  cases hk
  simp only [Addr.read,r162 r (by decide) l]
  change (u162 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 4096 = _
  rw [az];rfl
theorem k165 : flashAttention[165]? = some (cp_async_cg_shared_global ⟨⟨129⟩, 0⟩ ⟨⟨19⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest165 (r : Reach c 165 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[165]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 165 (idx 165 s)) := by
  rw [k165] at hk
  cases hk
  simp only [Addr.read,r164 r (by decide) l]
  change (u164 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 6144 = _
  rw [az];rfl
theorem k167 : flashAttention[167]? = some (cp_async_cg_shared_global ⟨⟨130⟩, 0⟩ ⟨⟨20⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest167 (r : Reach c 167 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[167]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 167 (idx 167 s)) := by
  rw [k167] at hk
  cases hk
  simp only [Addr.read,r166 r (by decide) l]
  change (u166 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 8192 = _
  rw [az];rfl
theorem k169 : flashAttention[169]? = some (cp_async_cg_shared_global ⟨⟨131⟩, 0⟩ ⟨⟨21⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest169 (r : Reach c 169 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[169]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 169 (idx 169 s)) := by
  rw [k169] at hk
  cases hk
  simp only [Addr.read,r168 r (by decide) l]
  change (u168 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 10240 = _
  rw [az];rfl
theorem k171 : flashAttention[171]? = some (cp_async_cg_shared_global ⟨⟨132⟩, 0⟩ ⟨⟨22⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest171 (r : Reach c 171 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[171]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 171 (idx 171 s)) := by
  rw [k171] at hk
  cases hk
  simp only [Addr.read,r170 r (by decide) l]
  change (u170 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 12288 = _
  rw [az];rfl
theorem k173 : flashAttention[173]? = some (cp_async_cg_shared_global ⟨⟨133⟩, 0⟩ ⟨⟨23⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest173 (r : Reach c 173 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[173]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 173 (idx 173 s)) := by
  rw [k173] at hk
  cases hk
  simp only [Addr.read,r172 r (by decide) l]
  change (u172 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 14336 = _
  rw [az];rfl
theorem k176 : flashAttention[176]? = some (cp_async_cg_shared_global ⟨⟨134⟩, 0⟩ ⟨⟨24⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest176 (r : Reach c 176 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[176]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 176 (idx 176 s)) := by
  rw [k176] at hk
  cases hk
  simp only [Addr.read,r175 r (by decide) l]
  change (u175 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 32768 = _
  rw [az];rfl
theorem k178 : flashAttention[178]? = some (cp_async_cg_shared_global ⟨⟨135⟩, 0⟩ ⟨⟨25⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest178 (r : Reach c 178 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[178]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 178 (idx 178 s)) := by
  rw [k178] at hk
  cases hk
  simp only [Addr.read,r177 r (by decide) l]
  change (u177 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 34816 = _
  rw [az];rfl
theorem k180 : flashAttention[180]? = some (cp_async_cg_shared_global ⟨⟨136⟩, 0⟩ ⟨⟨26⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest180 (r : Reach c 180 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[180]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 180 (idx 180 s)) := by
  rw [k180] at hk
  cases hk
  simp only [Addr.read,r179 r (by decide) l]
  change (u179 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 36864 = _
  rw [az];rfl
theorem k182 : flashAttention[182]? = some (cp_async_cg_shared_global ⟨⟨137⟩, 0⟩ ⟨⟨27⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest182 (r : Reach c 182 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[182]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 182 (idx 182 s)) := by
  rw [k182] at hk
  cases hk
  simp only [Addr.read,r181 r (by decide) l]
  change (u181 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 38912 = _
  rw [az];rfl
theorem k184 : flashAttention[184]? = some (cp_async_cg_shared_global ⟨⟨138⟩, 0⟩ ⟨⟨28⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest184 (r : Reach c 184 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[184]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 184 (idx 184 s)) := by
  rw [k184] at hk
  cases hk
  simp only [Addr.read,r183 r (by decide) l]
  change (u183 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 40960 = _
  rw [az];rfl
theorem k186 : flashAttention[186]? = some (cp_async_cg_shared_global ⟨⟨139⟩, 0⟩ ⟨⟨29⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest186 (r : Reach c 186 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[186]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 186 (idx 186 s)) := by
  rw [k186] at hk
  cases hk
  simp only [Addr.read,r185 r (by decide) l]
  change (u185 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 43008 = _
  rw [az];rfl
theorem k188 : flashAttention[188]? = some (cp_async_cg_shared_global ⟨⟨140⟩, 0⟩ ⟨⟨30⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest188 (r : Reach c 188 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[188]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 188 (idx 188 s)) := by
  rw [k188] at hk
  cases hk
  simp only [Addr.read,r187 r (by decide) l]
  change (u187 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 45056 = _
  rw [az];rfl
theorem k190 : flashAttention[190]? = some (cp_async_cg_shared_global ⟨⟨141⟩, 0⟩ ⟨⟨31⟩, 0⟩ (.reg ⟨126⟩)) := rfl
theorem dest190 (r : Reach c 190 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[190]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 190 (idx 190 s)) := by
  rw [k190] at hk
  cases hk
  simp only [Addr.read,r189 r (by decide) l]
  change (u189 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 47104 = _
  rw [az];rfl
theorem k237 : flashAttention[237]? = some (cp_async_cg_shared_global ⟨⟨142⟩, 0⟩ ⟨⟨32⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest237 (r : Reach c 237 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[237]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 237 (idx 237 s)) := by
  rw [k237] at hk
  cases hk
  simp only [Addr.read,r235 r (by decide) l]
  change (u235 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 16384 = _
  rw [az];rfl
theorem k239 : flashAttention[239]? = some (cp_async_cg_shared_global ⟨⟨144⟩, 0⟩ ⟨⟨33⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest239 (r : Reach c 239 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[239]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 239 (idx 239 s)) := by
  rw [k239] at hk
  cases hk
  simp only [Addr.read,r238 r (by decide) l]
  change (u238 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 18432 = _
  rw [az];rfl
theorem k241 : flashAttention[241]? = some (cp_async_cg_shared_global ⟨⟨145⟩, 0⟩ ⟨⟨34⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest241 (r : Reach c 241 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[241]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 241 (idx 241 s)) := by
  rw [k241] at hk
  cases hk
  simp only [Addr.read,r240 r (by decide) l]
  change (u240 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 20480 = _
  rw [az];rfl
theorem k243 : flashAttention[243]? = some (cp_async_cg_shared_global ⟨⟨146⟩, 0⟩ ⟨⟨35⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest243 (r : Reach c 243 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[243]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 243 (idx 243 s)) := by
  rw [k243] at hk
  cases hk
  simp only [Addr.read,r242 r (by decide) l]
  change (u242 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 22528 = _
  rw [az];rfl
theorem k245 : flashAttention[245]? = some (cp_async_cg_shared_global ⟨⟨147⟩, 0⟩ ⟨⟨36⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest245 (r : Reach c 245 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[245]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 245 (idx 245 s)) := by
  rw [k245] at hk
  cases hk
  simp only [Addr.read,r244 r (by decide) l]
  change (u244 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 24576 = _
  rw [az];rfl
theorem k247 : flashAttention[247]? = some (cp_async_cg_shared_global ⟨⟨148⟩, 0⟩ ⟨⟨37⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest247 (r : Reach c 247 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[247]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 247 (idx 247 s)) := by
  rw [k247] at hk
  cases hk
  simp only [Addr.read,r246 r (by decide) l]
  change (u246 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 26624 = _
  rw [az];rfl
theorem k249 : flashAttention[249]? = some (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨38⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest249 (r : Reach c 249 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[249]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 249 (idx 249 s)) := by
  rw [k249] at hk
  cases hk
  simp only [Addr.read,r248 r (by decide) l]
  change (u248 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 28672 = _
  rw [az];rfl
theorem k251 : flashAttention[251]? = some (cp_async_cg_shared_global ⟨⟨150⟩, 0⟩ ⟨⟨39⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest251 (r : Reach c 251 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[251]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 251 (idx 251 s)) := by
  rw [k251] at hk
  cases hk
  simp only [Addr.read,r250 r (by decide) l]
  change (u250 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 30720 = _
  rw [az];rfl
theorem k254 : flashAttention[254]? = some (cp_async_cg_shared_global ⟨⟨151⟩, 0⟩ ⟨⟨40⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest254 (r : Reach c 254 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[254]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 254 (idx 254 s)) := by
  rw [k254] at hk
  cases hk
  simp only [Addr.read,r253 r (by decide) l]
  change (u253 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 49152 = _
  rw [az];rfl
theorem k256 : flashAttention[256]? = some (cp_async_cg_shared_global ⟨⟨152⟩, 0⟩ ⟨⟨41⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest256 (r : Reach c 256 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[256]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 256 (idx 256 s)) := by
  rw [k256] at hk
  cases hk
  simp only [Addr.read,r255 r (by decide) l]
  change (u255 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 51200 = _
  rw [az];rfl
theorem k258 : flashAttention[258]? = some (cp_async_cg_shared_global ⟨⟨153⟩, 0⟩ ⟨⟨42⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest258 (r : Reach c 258 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[258]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 258 (idx 258 s)) := by
  rw [k258] at hk
  cases hk
  simp only [Addr.read,r257 r (by decide) l]
  change (u257 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 53248 = _
  rw [az];rfl
theorem k260 : flashAttention[260]? = some (cp_async_cg_shared_global ⟨⟨154⟩, 0⟩ ⟨⟨43⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest260 (r : Reach c 260 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[260]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 260 (idx 260 s)) := by
  rw [k260] at hk
  cases hk
  simp only [Addr.read,r259 r (by decide) l]
  change (u259 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 55296 = _
  rw [az];rfl
theorem k262 : flashAttention[262]? = some (cp_async_cg_shared_global ⟨⟨155⟩, 0⟩ ⟨⟨44⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest262 (r : Reach c 262 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[262]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 262 (idx 262 s)) := by
  rw [k262] at hk
  cases hk
  simp only [Addr.read,r261 r (by decide) l]
  change (u261 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 57344 = _
  rw [az];rfl
theorem k264 : flashAttention[264]? = some (cp_async_cg_shared_global ⟨⟨156⟩, 0⟩ ⟨⟨45⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest264 (r : Reach c 264 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[264]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 264 (idx 264 s)) := by
  rw [k264] at hk
  cases hk
  simp only [Addr.read,r263 r (by decide) l]
  change (u263 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 59392 = _
  rw [az];rfl
theorem k266 : flashAttention[266]? = some (cp_async_cg_shared_global ⟨⟨157⟩, 0⟩ ⟨⟨46⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest266 (r : Reach c 266 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[266]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 266 (idx 266 s)) := by
  rw [k266] at hk
  cases hk
  simp only [Addr.read,r265 r (by decide) l]
  change (u265 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 61440 = _
  rw [az];rfl
theorem k268 : flashAttention[268]? = some (cp_async_cg_shared_global ⟨⟨158⟩, 0⟩ ⟨⟨47⟩, 0⟩ (.reg ⟨143⟩)) := rfl
theorem dest268 (r : Reach c 268 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[268]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 268 (idx 268 s)) := by
  rw [k268] at hk
  cases hk
  simp only [Addr.read,r267 r (by decide) l]
  change (u267 c.p c.x c.y c.z (tid c.w l) 0) + (0 : BitVec 32) = _
  rw [za]
  change (0 : BitVec 32) + sw (tid c.w l) + 63488 = _
  rw [az];rfl
theorem k1615 : flashAttention[1615]? = some (cp_async_cg_shared_global ⟨⟨841⟩, 0⟩ ⟨⟨67⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1615 (r : Reach c 1615 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1615]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1615 (idx 1615 s)) := by
  rw [k1615] at hk
  cases hk
  simp only [Addr.read,r1613 r (by decide) l]
  change (u1613 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1615 ≤ 656) by decide, show ¬(1615 ≤ 658 ∨ 1647 < 1615) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1617 : flashAttention[1617]? = some (cp_async_cg_shared_global ⟨⟨843⟩, 0⟩ ⟨⟨68⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1617 (r : Reach c 1617 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1617]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1617 (idx 1617 s)) := by
  rw [k1617] at hk
  cases hk
  simp only [Addr.read,r1616 r (by decide) l]
  change (u1616 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1616,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1617 ≤ 656) by decide, show ¬(1617 ≤ 658 ∨ 1647 < 1617) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1619 : flashAttention[1619]? = some (cp_async_cg_shared_global ⟨⟨844⟩, 0⟩ ⟨⟨69⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1619 (r : Reach c 1619 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1619]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1619 (idx 1619 s)) := by
  rw [k1619] at hk
  cases hk
  simp only [Addr.read,r1618 r (by decide) l]
  change (u1618 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1618,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1619 ≤ 656) by decide, show ¬(1619 ≤ 658 ∨ 1647 < 1619) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1621 : flashAttention[1621]? = some (cp_async_cg_shared_global ⟨⟨845⟩, 0⟩ ⟨⟨70⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1621 (r : Reach c 1621 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1621]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1621 (idx 1621 s)) := by
  rw [k1621] at hk
  cases hk
  simp only [Addr.read,r1620 r (by decide) l]
  change (u1620 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1620,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1621 ≤ 656) by decide, show ¬(1621 ≤ 658 ∨ 1647 < 1621) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1623 : flashAttention[1623]? = some (cp_async_cg_shared_global ⟨⟨846⟩, 0⟩ ⟨⟨71⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1623 (r : Reach c 1623 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1623]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1623 (idx 1623 s)) := by
  rw [k1623] at hk
  cases hk
  simp only [Addr.read,r1622 r (by decide) l]
  change (u1622 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1622,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1623 ≤ 656) by decide, show ¬(1623 ≤ 658 ∨ 1647 < 1623) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1625 : flashAttention[1625]? = some (cp_async_cg_shared_global ⟨⟨847⟩, 0⟩ ⟨⟨72⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1625 (r : Reach c 1625 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1625]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1625 (idx 1625 s)) := by
  rw [k1625] at hk
  cases hk
  simp only [Addr.read,r1624 r (by decide) l]
  change (u1624 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1624,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1625 ≤ 656) by decide, show ¬(1625 ≤ 658 ∨ 1647 < 1625) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1627 : flashAttention[1627]? = some (cp_async_cg_shared_global ⟨⟨848⟩, 0⟩ ⟨⟨73⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1627 (r : Reach c 1627 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1627]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1627 (idx 1627 s)) := by
  rw [k1627] at hk
  cases hk
  simp only [Addr.read,r1626 r (by decide) l]
  change (u1626 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1626,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1627 ≤ 656) by decide, show ¬(1627 ≤ 658 ∨ 1647 < 1627) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1629 : flashAttention[1629]? = some (cp_async_cg_shared_global ⟨⟨849⟩, 0⟩ ⟨⟨74⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1629 (r : Reach c 1629 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1629]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1629 (idx 1629 s)) := by
  rw [k1629] at hk
  cases hk
  simp only [Addr.read,r1628 r (by decide) l]
  change (u1628 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1628,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1629 ≤ 656) by decide, show ¬(1629 ≤ 658 ∨ 1647 < 1629) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1632 : flashAttention[1632]? = some (cp_async_cg_shared_global ⟨⟨850⟩, 0⟩ ⟨⟨75⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1632 (r : Reach c 1632 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1632]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1632 (idx 1632 s)) := by
  rw [k1632] at hk
  cases hk
  simp only [Addr.read,r1631 r (by decide) l]
  change (u1631 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1631,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1632 ≤ 656) by decide, show ¬(1632 ≤ 658 ∨ 1647 < 1632) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1634 : flashAttention[1634]? = some (cp_async_cg_shared_global ⟨⟨851⟩, 0⟩ ⟨⟨76⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1634 (r : Reach c 1634 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1634]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1634 (idx 1634 s)) := by
  rw [k1634] at hk
  cases hk
  simp only [Addr.read,r1633 r (by decide) l]
  change (u1633 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1633,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1634 ≤ 656) by decide, show ¬(1634 ≤ 658 ∨ 1647 < 1634) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1636 : flashAttention[1636]? = some (cp_async_cg_shared_global ⟨⟨852⟩, 0⟩ ⟨⟨77⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1636 (r : Reach c 1636 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1636]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1636 (idx 1636 s)) := by
  rw [k1636] at hk
  cases hk
  simp only [Addr.read,r1635 r (by decide) l]
  change (u1635 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1635,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1636 ≤ 656) by decide, show ¬(1636 ≤ 658 ∨ 1647 < 1636) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1638 : flashAttention[1638]? = some (cp_async_cg_shared_global ⟨⟨853⟩, 0⟩ ⟨⟨78⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1638 (r : Reach c 1638 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1638]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1638 (idx 1638 s)) := by
  rw [k1638] at hk
  cases hk
  simp only [Addr.read,r1637 r (by decide) l]
  change (u1637 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1637,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1638 ≤ 656) by decide, show ¬(1638 ≤ 658 ∨ 1647 < 1638) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1640 : flashAttention[1640]? = some (cp_async_cg_shared_global ⟨⟨854⟩, 0⟩ ⟨⟨79⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1640 (r : Reach c 1640 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1640]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1640 (idx 1640 s)) := by
  rw [k1640] at hk
  cases hk
  simp only [Addr.read,r1639 r (by decide) l]
  change (u1639 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1639,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1640 ≤ 656) by decide, show ¬(1640 ≤ 658 ∨ 1647 < 1640) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1642 : flashAttention[1642]? = some (cp_async_cg_shared_global ⟨⟨855⟩, 0⟩ ⟨⟨80⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1642 (r : Reach c 1642 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1642]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1642 (idx 1642 s)) := by
  rw [k1642] at hk
  cases hk
  simp only [Addr.read,r1641 r (by decide) l]
  change (u1641 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1641,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1642 ≤ 656) by decide, show ¬(1642 ≤ 658 ∨ 1647 < 1642) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1644 : flashAttention[1644]? = some (cp_async_cg_shared_global ⟨⟨856⟩, 0⟩ ⟨⟨81⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1644 (r : Reach c 1644 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1644]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1644 (idx 1644 s)) := by
  rw [k1644] at hk
  cases hk
  simp only [Addr.read,r1643 r (by decide) l]
  change (u1643 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1643,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1644 ≤ 656) by decide, show ¬(1644 ≤ 658 ∨ 1647 < 1644) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl
theorem k1646 : flashAttention[1646]? = some (cp_async_cg_shared_global ⟨⟨857⟩, 0⟩ ⟨⟨82⟩, 0⟩ (.reg ⟨842⟩)) := rfl
theorem dest1646 (r : Reach c 1646 s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[1646]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark 1646 (idx 1646 s)) := by
  rw [k1646] at hk
  cases hk
  simp only [Addr.read,r1645 r (by decide) l]
  change (u1645 c.p c.x c.y c.z (tid c.w l) ((s.warp 0).r32 ⟨1379⟩).toNat) + (0 : BitVec 32) = _
  rw [za]
  simp only [u1645,u1613,u1612,u1611,u1566,u156,az,idx,tick,cnt]
  rcases (show ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 0 ∨ ((s.warp 0).r32 ⟨1379⟩).toNat%2 = 1 by omega) with h|h <;>
    simp only [h,show ¬(1646 ≤ 656) by decide, show ¬(1646 ≤ 658 ∨ 1647 < 1646) by decide,↓reduceIte] <;>
    rw [BitVec.add_comm _ (u155 ..)] <;> try rw [BitVec.add_assoc]
  all_goals rfl

theorem dest (r : Reach c a s) (l : Fin 32) (d : Addr 32) (src : Addr 64) (z : Src32)
    (hk : flashAttention[a]? = some (cp_async_cg_shared_global d src z)) :
    d.read (s.warp l).r32 = slot (tid c.w l) (mark a (idx a s)) := by
  have h := getcp hk
  simp [cpCheck,cpSites] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dest159 r l d src z hk
  · exact dest161 r l d src z hk
  · exact dest163 r l d src z hk
  · exact dest165 r l d src z hk
  · exact dest167 r l d src z hk
  · exact dest169 r l d src z hk
  · exact dest171 r l d src z hk
  · exact dest173 r l d src z hk
  · exact dest176 r l d src z hk
  · exact dest178 r l d src z hk
  · exact dest180 r l d src z hk
  · exact dest182 r l d src z hk
  · exact dest184 r l d src z hk
  · exact dest186 r l d src z hk
  · exact dest188 r l d src z hk
  · exact dest190 r l d src z hk
  · exact dest237 r l d src z hk
  · exact dest239 r l d src z hk
  · exact dest241 r l d src z hk
  · exact dest243 r l d src z hk
  · exact dest245 r l d src z hk
  · exact dest247 r l d src z hk
  · exact dest249 r l d src z hk
  · exact dest251 r l d src z hk
  · exact dest254 r l d src z hk
  · exact dest256 r l d src z hk
  · exact dest258 r l d src z hk
  · exact dest260 r l d src z hk
  · exact dest262 r l d src z hk
  · exact dest264 r l d src z hk
  · exact dest266 r l d src z hk
  · exact dest268 r l d src z hk
  · exact dest1615 r l d src z hk
  · exact dest1617 r l d src z hk
  · exact dest1619 r l d src z hk
  · exact dest1621 r l d src z hk
  · exact dest1623 r l d src z hk
  · exact dest1625 r l d src z hk
  · exact dest1627 r l d src z hk
  · exact dest1629 r l d src z hk
  · exact dest1632 r l d src z hk
  · exact dest1634 r l d src z hk
  · exact dest1636 r l d src z hk
  · exact dest1638 r l d src z hk
  · exact dest1640 r l d src z hk
  · exact dest1642 r l d src z hk
  · exact dest1644 r l d src z hk
  · exact dest1646 r l d src z hk

theorem queue (r : Reach c a s) (l : Fin 32) :
    ∃ j, j < 2 ∧ (a ≤ 1863 → j = idx a s) ∧ aq (s.async l) = (seqQ a j).map (slot (tid c.w l)) := by
  induction r with
  | init h hs => rw [hs];exact ⟨0,by decide,fun _ => rfl,rfl⟩
  | @next j t i rt hk hc _ ih =>
    obtain ⟨j',hj',hh,ih⟩ := ih
    refine ⟨nextIdx j j',by unfold nextIdx;split <;> omega,?_,?_⟩
    · intro hle;rw [idx_next rt hk hc,hh (by omega)]
    have he : queCheck j i = true := by simpa using allIdx_get _ _ queChecks j i hk
    have hf : seqQ (j+1) (nextIdx j j') = nextQ j j' i := by
      simp only [queCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at he
      rcases (show j' = 0 ∨ j' = 1 by omega) with h|h
      · rw [h];exact he.1
      · rw [h];exact he.2.resolve_left (by
          intro hj
          have h0 := hh (by omega)
          simp [h,idx,tick,show j ≤ 656 by omega] at h0)
    rw [hf]
    apply nextQ_step _ _ _ _ _ _ _ ih _ (guardOK hk)
    intro d src z hi
    subst i
    have hm := getcp hk
    simp [cpCheck,cpSites] at hm
    rw [hh (by omega)]
    exact dest rt l d src z hk
  | @jump j d t i lbl rt hk hc hd _ ih =>
    have he := branch hk hc hd
    obtain ⟨j',hj',hh,ih⟩ := ih
    have hj : j ≤ 1863 := by simp [Edges] at he;omega
    rw [hh hj] at ih
    have hz : j = 656 → (cnt t).toNat = 0 := by
      intro e;subst j; unfold cnt; rw [rt.inv.i1379 (by decide) (by decide) 0];rfl
    by_cases h : d ≤ 1863
    · have heq : idx d t = idx j t := by unfold idx; rw [tick_jump _ (by decide) h he hz]
      refine ⟨idx d t,by unfold idx;omega,fun _ => rfl,?_⟩
      rw [heq,ih]
      simp [Edges] at he
      rcases he with hh|hh|hh|hh|hh|hh <;> obtain ⟨rfl,rfl⟩ := hh <;> rfl
    · simp [Edges] at he
      rcases he with hh|hh|hh|hh|hh|hh <;> try omega
      all_goals obtain ⟨rfl,rfl⟩ := hh
      · exact ⟨0,by decide,by intro;omega,ih⟩
      · exact ⟨idx 670 t,by unfold idx;omega,by intro;omega,ih⟩
  | mem _ _ _ ih => exact ih
end FA
--- AGENT
