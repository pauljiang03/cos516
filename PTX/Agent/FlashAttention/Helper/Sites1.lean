import Agent.FlashAttention.Helper.CopySite
--- AGENT
namespace FA
open Instr TA
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
variable {c : Ctx} {a : Nat} {s : State}
variable {gx gy : Nat}

theorem zactive (r : Reach c a s) (h : Bound c gx gy) (h' : 270 < a ∧ a ≤ 1863) :
    c.z < nT c.p := by
  have hm := r.inv.pos h'.1 h'.2
  rw [r.env.1, show zOf s = b c.z from (r.env.2 0).2.2.2] at hm
  exact h.active _ h.z hm

theorem addzero (x : BitVec 64) : x + 0 = x := BitVec.add_zero x
theorem k158 : flashAttention[158]? = some (selp_b32 ⟨126⟩ 16 0 ⟨3⟩) := rfl
theorem size158 (r : Reach c a s) (h : 158 < a ∧ a ≤ 190) (l : Fin 32) :
    ((s.warp l).r32 ⟨126⟩).toNat ≤ 16 := by
  refine keep (lo := 158) (hi := 190) (Instr.wr32 ⟨126⟩)
    (fun w => ((w l).r32 ⟨126⟩).toNat ≤ 16) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h; rw [fr32 _ _ _ hw]; exact h
  · intro t i ht hk;rw [k158] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read];split <;> decide
theorem k236 : flashAttention[236]? = some (selp_b32 ⟨143⟩ 16 0 ⟨4⟩) := rfl
theorem size236 (r : Reach c a s) (h : 236 < a ∧ a ≤ 268) (l : Fin 32) :
    ((s.warp l).r32 ⟨143⟩).toNat ≤ 16 := by
  refine keep (lo := 236) (hi := 268) (Instr.wr32 ⟨143⟩)
    (fun w => ((w l).r32 ⟨143⟩).toNat ≤ 16) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h; rw [fr32 _ _ _ hw]; exact h
  · intro t i ht hk;rw [k236] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read];split <;> decide
theorem k1614 : flashAttention[1614]? = some (selp_b32 ⟨842⟩ 16 0 ⟨7⟩) := rfl
theorem size1614 (r : Reach c a s) (h : 1614 < a ∧ a ≤ 1646) (l : Fin 32) :
    ((s.warp l).r32 ⟨842⟩).toNat ≤ 16 := by
  refine keep (lo := 1614) (hi := 1646) (Instr.wr32 ⟨842⟩)
    (fun w => ((w l).r32 ⟨842⟩).toNat ≤ 16) ?_ (by decide +kernel) ?_ r h
  · intro i t hw h; rw [fr32 _ _ _ hw]; exact h
  · intro t i ht hk;rw [k1614] at hk;cases hk
    simp only [step,stepActive,onActive,ite_true,set32_r32,ite_eq_left rfl,Src.read];split <;> decide
theorem k905 : flashAttention[905]? = some (cp_async_wait_group 2) := rfl
theorem site905 (r : Reach c 905 s) (h : Bound c gx gy) : Site c gx gy 905 s (cp_async_wait_group 2) := by
  apply wait_site r (by decide) (by decide +kernel) (by decide)
  intro j
  apply wcheck
  exact (show ∀ j : Fin 2, ((seqQ 905 j.val).done 2).all (fun k => k < 32 && !((seqQ 905 j.val).wait 2).all.contains k) = true by decide +kernel) j
theorem k1865 : flashAttention[1865]? = some (cp_async_wait_group 0) := rfl
theorem site1865 (r : Reach c 1865 s) (h : Bound c gx gy) : Site c gx gy 1865 s (cp_async_wait_group 0) := by
  apply wait_site r (by decide) (by decide +kernel) (by decide)
  intro j
  apply wcheck
  exact (show ∀ j : Fin 2, ((seqQ 1865 j.val).done 0).all (fun k => k < 32 && !((seqQ 1865 j.val).wait 0).all.contains k) = true by decide +kernel) j
theorem site674 (r : Reach c 674 s) (h : Bound c gx gy) :
    Site c gx gy 674 s (rem_s32 ⟨1380⟩ (.reg ⟨1⟩) (.reg ⟨2⟩)) := by
  refine g_alone (by decide) ?_ (by simp [Instr.accesses])
  intro l
  change (s.warp l).r32 ⟨2⟩ ≠ 0
  rw [r18 r (by decide) l,u18]
  intro he
  have hh := h.tiles
  rw [he] at hh
  have := h.len
  simp at hh;omega
theorem k71 : flashAttention[71]? = some (ld_global_v4_b32 #v[⟨94⟩, ⟨95⟩, ⟨96⟩, ⟨97⟩] ⟨⟨8⟩, 0⟩) := rfl
theorem site71 (r : Reach c 71 s) (h : Bound c gx gy) : Site c gx gy 71 s (ld_global_v4_b32 #v[⟨94⟩, ⟨95⟩, ⟨96⟩, ⟨97⟩] ⟨⟨8⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r59 r (by decide) l,addzero]
  exact addr59 h _ (tl _ _)
theorem k76 : flashAttention[76]? = some (ld_global_v4_b32 #v[⟨98⟩, ⟨99⟩, ⟨100⟩, ⟨101⟩] ⟨⟨9⟩, 0⟩) := rfl
theorem site76 (r : Reach c 76 s) (h : Bound c gx gy) : Site c gx gy 76 s (ld_global_v4_b32 #v[⟨98⟩, ⟨99⟩, ⟨100⟩, ⟨101⟩] ⟨⟨9⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r60 r (by decide) l,addzero]
  exact addr60 h _ (tl _ _)
theorem k81 : flashAttention[81]? = some (ld_global_v4_b32 #v[⟨102⟩, ⟨103⟩, ⟨104⟩, ⟨105⟩] ⟨⟨10⟩, 0⟩) := rfl
theorem site81 (r : Reach c 81 s) (h : Bound c gx gy) : Site c gx gy 81 s (ld_global_v4_b32 #v[⟨102⟩, ⟨103⟩, ⟨104⟩, ⟨105⟩] ⟨⟨10⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r61 r (by decide) l,addzero]
  exact addr61 h _ (tl _ _)
theorem k86 : flashAttention[86]? = some (ld_global_v4_b32 #v[⟨106⟩, ⟨107⟩, ⟨108⟩, ⟨109⟩] ⟨⟨11⟩, 0⟩) := rfl
theorem site86 (r : Reach c 86 s) (h : Bound c gx gy) : Site c gx gy 86 s (ld_global_v4_b32 #v[⟨106⟩, ⟨107⟩, ⟨108⟩, ⟨109⟩] ⟨⟨11⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r62 r (by decide) l,addzero]
  exact addr62 h _ (tl _ _)
theorem k91 : flashAttention[91]? = some (ld_global_v4_b32 #v[⟨110⟩, ⟨111⟩, ⟨112⟩, ⟨113⟩] ⟨⟨12⟩, 0⟩) := rfl
theorem site91 (r : Reach c 91 s) (h : Bound c gx gy) : Site c gx gy 91 s (ld_global_v4_b32 #v[⟨110⟩, ⟨111⟩, ⟨112⟩, ⟨113⟩] ⟨⟨12⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r63 r (by decide) l,addzero]
  exact addr63 h _ (tl _ _)
theorem k96 : flashAttention[96]? = some (ld_global_v4_b32 #v[⟨114⟩, ⟨115⟩, ⟨116⟩, ⟨117⟩] ⟨⟨13⟩, 0⟩) := rfl
theorem site96 (r : Reach c 96 s) (h : Bound c gx gy) : Site c gx gy 96 s (ld_global_v4_b32 #v[⟨114⟩, ⟨115⟩, ⟨116⟩, ⟨117⟩] ⟨⟨13⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r64 r (by decide) l,addzero]
  exact addr64 h _ (tl _ _)
theorem k101 : flashAttention[101]? = some (ld_global_v4_b32 #v[⟨118⟩, ⟨119⟩, ⟨120⟩, ⟨121⟩] ⟨⟨14⟩, 0⟩) := rfl
theorem site101 (r : Reach c 101 s) (h : Bound c gx gy) : Site c gx gy 101 s (ld_global_v4_b32 #v[⟨118⟩, ⟨119⟩, ⟨120⟩, ⟨121⟩] ⟨⟨14⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r65 r (by decide) l,addzero]
  exact addr65 h _ (tl _ _)
theorem k106 : flashAttention[106]? = some (ld_global_v4_b32 #v[⟨122⟩, ⟨123⟩, ⟨124⟩, ⟨125⟩] ⟨⟨15⟩, 0⟩) := rfl
theorem site106 (r : Reach c 106 s) (h : Bound c gx gy) : Site c gx gy 106 s (ld_global_v4_b32 #v[⟨122⟩, ⟨123⟩, ⟨124⟩, ⟨125⟩] ⟨⟨15⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r66 r (by decide) l,addzero]
  exact addr66 h _ (tl _ _)
theorem site159 (r : Reach c 159 s) (h : Bound c gx gy) : Site c gx gy 159 s (cp_async_cg_shared_global ⟨⟨17⟩, 0⟩ ⟨⟨16⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k159 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r125 r (by decide) l,addzero]
    exact addr125 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site161 (r : Reach c 161 s) (h : Bound c gx gy) : Site c gx gy 161 s (cp_async_cg_shared_global ⟨⟨127⟩, 0⟩ ⟨⟨17⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k161 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r126 r (by decide) l,addzero]
    exact addr126 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site163 (r : Reach c 163 s) (h : Bound c gx gy) : Site c gx gy 163 s (cp_async_cg_shared_global ⟨⟨128⟩, 0⟩ ⟨⟨18⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k163 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r127 r (by decide) l,addzero]
    exact addr127 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site165 (r : Reach c 165 s) (h : Bound c gx gy) : Site c gx gy 165 s (cp_async_cg_shared_global ⟨⟨129⟩, 0⟩ ⟨⟨19⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k165 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r128 r (by decide) l,addzero]
    exact addr128 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site167 (r : Reach c 167 s) (h : Bound c gx gy) : Site c gx gy 167 s (cp_async_cg_shared_global ⟨⟨130⟩, 0⟩ ⟨⟨20⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k167 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r129 r (by decide) l,addzero]
    exact addr129 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site169 (r : Reach c 169 s) (h : Bound c gx gy) : Site c gx gy 169 s (cp_async_cg_shared_global ⟨⟨131⟩, 0⟩ ⟨⟨21⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k169 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r130 r (by decide) l,addzero]
    exact addr130 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site171 (r : Reach c 171 s) (h : Bound c gx gy) : Site c gx gy 171 s (cp_async_cg_shared_global ⟨⟨132⟩, 0⟩ ⟨⟨22⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k171 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r131 r (by decide) l,addzero]
    exact addr131 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site173 (r : Reach c 173 s) (h : Bound c gx gy) : Site c gx gy 173 s (cp_async_cg_shared_global ⟨⟨133⟩, 0⟩ ⟨⟨23⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k173 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r132 r (by decide) l,addzero]
    exact addr132 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site176 (r : Reach c 176 s) (h : Bound c gx gy) : Site c gx gy 176 s (cp_async_cg_shared_global ⟨⟨134⟩, 0⟩ ⟨⟨24⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k176 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r145 r (by decide) l,addzero]
    exact addr145 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site178 (r : Reach c 178 s) (h : Bound c gx gy) : Site c gx gy 178 s (cp_async_cg_shared_global ⟨⟨135⟩, 0⟩ ⟨⟨25⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k178 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r146 r (by decide) l,addzero]
    exact addr146 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site180 (r : Reach c 180 s) (h : Bound c gx gy) : Site c gx gy 180 s (cp_async_cg_shared_global ⟨⟨136⟩, 0⟩ ⟨⟨26⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k180 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r147 r (by decide) l,addzero]
    exact addr147 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site182 (r : Reach c 182 s) (h : Bound c gx gy) : Site c gx gy 182 s (cp_async_cg_shared_global ⟨⟨137⟩, 0⟩ ⟨⟨27⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k182 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r148 r (by decide) l,addzero]
    exact addr148 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site184 (r : Reach c 184 s) (h : Bound c gx gy) : Site c gx gy 184 s (cp_async_cg_shared_global ⟨⟨138⟩, 0⟩ ⟨⟨28⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k184 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r149 r (by decide) l,addzero]
    exact addr149 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site186 (r : Reach c 186 s) (h : Bound c gx gy) : Site c gx gy 186 s (cp_async_cg_shared_global ⟨⟨139⟩, 0⟩ ⟨⟨29⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k186 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r150 r (by decide) l,addzero]
    exact addr150 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site188 (r : Reach c 188 s) (h : Bound c gx gy) : Site c gx gy 188 s (cp_async_cg_shared_global ⟨⟨140⟩, 0⟩ ⟨⟨30⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k188 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r151 r (by decide) l,addzero]
    exact addr151 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site190 (r : Reach c 190 s) (h : Bound c gx gy) : Site c gx gy 190 s (cp_async_cg_shared_global ⟨⟨141⟩, 0⟩ ⟨⟨31⟩, 0⟩ (.reg ⟨126⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k190 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r152 r (by decide) l,addzero]
    exact addr152 h _ (tl _ _)
  · exact size158 r (by decide)
theorem site237 (r : Reach c 237 s) (h : Bound c gx gy) : Site c gx gy 237 s (cp_async_cg_shared_global ⟨⟨142⟩, 0⟩ ⟨⟨32⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k237 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r211 r (by decide) l,addzero]
    exact addr211 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site239 (r : Reach c 239 s) (h : Bound c gx gy) : Site c gx gy 239 s (cp_async_cg_shared_global ⟨⟨144⟩, 0⟩ ⟨⟨33⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k239 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r212 r (by decide) l,addzero]
    exact addr212 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site241 (r : Reach c 241 s) (h : Bound c gx gy) : Site c gx gy 241 s (cp_async_cg_shared_global ⟨⟨145⟩, 0⟩ ⟨⟨34⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k241 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r213 r (by decide) l,addzero]
    exact addr213 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site243 (r : Reach c 243 s) (h : Bound c gx gy) : Site c gx gy 243 s (cp_async_cg_shared_global ⟨⟨146⟩, 0⟩ ⟨⟨35⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k243 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r214 r (by decide) l,addzero]
    exact addr214 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site245 (r : Reach c 245 s) (h : Bound c gx gy) : Site c gx gy 245 s (cp_async_cg_shared_global ⟨⟨147⟩, 0⟩ ⟨⟨36⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k245 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r215 r (by decide) l,addzero]
    exact addr215 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site247 (r : Reach c 247 s) (h : Bound c gx gy) : Site c gx gy 247 s (cp_async_cg_shared_global ⟨⟨148⟩, 0⟩ ⟨⟨37⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k247 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r216 r (by decide) l,addzero]
    exact addr216 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site249 (r : Reach c 249 s) (h : Bound c gx gy) : Site c gx gy 249 s (cp_async_cg_shared_global ⟨⟨149⟩, 0⟩ ⟨⟨38⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k249 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r217 r (by decide) l,addzero]
    exact addr217 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site251 (r : Reach c 251 s) (h : Bound c gx gy) : Site c gx gy 251 s (cp_async_cg_shared_global ⟨⟨150⟩, 0⟩ ⟨⟨39⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k251 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r218 r (by decide) l,addzero]
    exact addr218 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site254 (r : Reach c 254 s) (h : Bound c gx gy) : Site c gx gy 254 s (cp_async_cg_shared_global ⟨⟨151⟩, 0⟩ ⟨⟨40⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k254 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r227 r (by decide) l,addzero]
    exact addr227 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site256 (r : Reach c 256 s) (h : Bound c gx gy) : Site c gx gy 256 s (cp_async_cg_shared_global ⟨⟨152⟩, 0⟩ ⟨⟨41⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k256 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r228 r (by decide) l,addzero]
    exact addr228 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site258 (r : Reach c 258 s) (h : Bound c gx gy) : Site c gx gy 258 s (cp_async_cg_shared_global ⟨⟨153⟩, 0⟩ ⟨⟨42⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k258 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r229 r (by decide) l,addzero]
    exact addr229 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site260 (r : Reach c 260 s) (h : Bound c gx gy) : Site c gx gy 260 s (cp_async_cg_shared_global ⟨⟨154⟩, 0⟩ ⟨⟨43⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k260 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r230 r (by decide) l,addzero]
    exact addr230 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site262 (r : Reach c 262 s) (h : Bound c gx gy) : Site c gx gy 262 s (cp_async_cg_shared_global ⟨⟨155⟩, 0⟩ ⟨⟨44⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k262 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r231 r (by decide) l,addzero]
    exact addr231 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site264 (r : Reach c 264 s) (h : Bound c gx gy) : Site c gx gy 264 s (cp_async_cg_shared_global ⟨⟨156⟩, 0⟩ ⟨⟨45⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k264 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r232 r (by decide) l,addzero]
    exact addr232 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site266 (r : Reach c 266 s) (h : Bound c gx gy) : Site c gx gy 266 s (cp_async_cg_shared_global ⟨⟨157⟩, 0⟩ ⟨⟨46⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k266 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r233 r (by decide) l,addzero]
    exact addr233 h _ (tl _ _)
  · exact size236 r (by decide)
theorem site268 (r : Reach c 268 s) (h : Bound c gx gy) : Site c gx gy 268 s (cp_async_cg_shared_global ⟨⟨158⟩, 0⟩ ⟨⟨47⟩, 0⟩ (.reg ⟨143⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k268 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r234 r (by decide) l,addzero]
    exact addr234 h _ (tl _ _)
  · exact size236 r (by decide)
theorem k704 : flashAttention[704]? = some (ld_global_v4_b32 #v[⟨376⟩, ⟨377⟩, ⟨378⟩, ⟨379⟩] ⟨⟨59⟩, 0⟩) := rfl
theorem site704 (r : Reach c 704 s) (h : Bound c gx gy) : Site c gx gy 704 s (ld_global_v4_b32 #v[⟨376⟩, ⟨377⟩, ⟨378⟩, ⟨379⟩] ⟨⟨59⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r692 r (by decide) l,addzero]
  exact addr692 h _ (tl _ _) (zactive r h (by decide))
theorem k713 : flashAttention[713]? = some (ld_global_v4_b32 #v[⟨380⟩, ⟨381⟩, ⟨382⟩, ⟨383⟩] ⟨⟨60⟩, 0⟩) := rfl
theorem site713 (r : Reach c 713 s) (h : Bound c gx gy) : Site c gx gy 713 s (ld_global_v4_b32 #v[⟨380⟩, ⟨381⟩, ⟨382⟩, ⟨383⟩] ⟨⟨60⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r693 r (by decide) l,addzero]
  exact addr693 h _ (tl _ _) (zactive r h (by decide))
theorem k722 : flashAttention[722]? = some (ld_global_v4_b32 #v[⟨384⟩, ⟨385⟩, ⟨386⟩, ⟨387⟩] ⟨⟨61⟩, 0⟩) := rfl
theorem site722 (r : Reach c 722 s) (h : Bound c gx gy) : Site c gx gy 722 s (ld_global_v4_b32 #v[⟨384⟩, ⟨385⟩, ⟨386⟩, ⟨387⟩] ⟨⟨61⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r694 r (by decide) l,addzero]
  exact addr694 h _ (tl _ _) (zactive r h (by decide))
theorem k731 : flashAttention[731]? = some (ld_global_v4_b32 #v[⟨388⟩, ⟨389⟩, ⟨390⟩, ⟨391⟩] ⟨⟨62⟩, 0⟩) := rfl
theorem site731 (r : Reach c 731 s) (h : Bound c gx gy) : Site c gx gy 731 s (ld_global_v4_b32 #v[⟨388⟩, ⟨389⟩, ⟨390⟩, ⟨391⟩] ⟨⟨62⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r695 r (by decide) l,addzero]
  exact addr695 h _ (tl _ _) (zactive r h (by decide))
theorem k740 : flashAttention[740]? = some (ld_global_v4_b32 #v[⟨392⟩, ⟨393⟩, ⟨394⟩, ⟨395⟩] ⟨⟨63⟩, 0⟩) := rfl
theorem site740 (r : Reach c 740 s) (h : Bound c gx gy) : Site c gx gy 740 s (ld_global_v4_b32 #v[⟨392⟩, ⟨393⟩, ⟨394⟩, ⟨395⟩] ⟨⟨63⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r696 r (by decide) l,addzero]
  exact addr696 h _ (tl _ _) (zactive r h (by decide))
theorem k749 : flashAttention[749]? = some (ld_global_v4_b32 #v[⟨396⟩, ⟨397⟩, ⟨398⟩, ⟨399⟩] ⟨⟨64⟩, 0⟩) := rfl
theorem site749 (r : Reach c 749 s) (h : Bound c gx gy) : Site c gx gy 749 s (ld_global_v4_b32 #v[⟨396⟩, ⟨397⟩, ⟨398⟩, ⟨399⟩] ⟨⟨64⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r697 r (by decide) l,addzero]
  exact addr697 h _ (tl _ _) (zactive r h (by decide))
theorem k758 : flashAttention[758]? = some (ld_global_v4_b32 #v[⟨400⟩, ⟨401⟩, ⟨402⟩, ⟨403⟩] ⟨⟨65⟩, 0⟩) := rfl
theorem site758 (r : Reach c 758 s) (h : Bound c gx gy) : Site c gx gy 758 s (ld_global_v4_b32 #v[⟨400⟩, ⟨401⟩, ⟨402⟩, ⟨403⟩] ⟨⟨65⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r698 r (by decide) l,addzero]
  exact addr698 h _ (tl _ _) (zactive r h (by decide))
theorem k767 : flashAttention[767]? = some (ld_global_v4_b32 #v[⟨404⟩, ⟨405⟩, ⟨406⟩, ⟨407⟩] ⟨⟨66⟩, 0⟩) := rfl
theorem site767 (r : Reach c 767 s) (h : Bound c gx gy) : Site c gx gy 767 s (ld_global_v4_b32 #v[⟨404⟩, ⟨405⟩, ⟨406⟩, ⟨407⟩] ⟨⟨66⟩, 0⟩) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 0 16 (by decide) ?_ rfl (by decide) rfl (by change false = true ↔ 0 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r699 r (by decide) l,addzero]
  exact addr699 h _ (tl _ _) (zactive r h (by decide))
theorem k910 : flashAttention[910]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨493⟩, ⟨494⟩, ⟨517⟩, ⟨518⟩] ⟨⟨861⟩, 0⟩) := rfl
theorem site910 (r : Reach c 910 s) (h : Bound c gx gy) : Site c gx gy 910 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨493⟩, ⟨494⟩, ⟨517⟩, ⟨518⟩] ⟨⟨861⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r909 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits910 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro _
        have hv : ∀ t : Fin 128, ∀ j : Fin 2, (u909 p0 0 0 0 t.val j.val + 0).toNat < 65536 := by decide +kernel
        have hh : (u909 p0 0 0 0 (tid c.w m) ((cnt s).toNat%2) + 0).toNat < 65536 :=
          hv ⟨_,tl c.w m⟩ ⟨_,by omega⟩
        simp only [u909,u914,u908,u907,u904,Nat.mod_mod] at hh ⊢
        exact hh
    · intro h;exact absurd h (by decide +kernel)
theorem k911 : flashAttention[911]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨605⟩, ⟨606⟩, ⟨625⟩, ⟨626⟩] ⟨⟨861⟩, 128⟩) := rfl
theorem site911 (r : Reach c 911 s) (h : Bound c gx gy) : Site c gx gy 911 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨605⟩, ⟨606⟩, ⟨625⟩, ⟨626⟩] ⟨⟨861⟩, 128⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r909 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits911 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro _
        have hv : ∀ t : Fin 128, ∀ j : Fin 2, (u909 p0 0 0 0 t.val j.val + 128).toNat < 65536 := by decide +kernel
        have hh : (u909 p0 0 0 0 (tid c.w m) ((cnt s).toNat%2) + 128).toNat < 65536 :=
          hv ⟨_,tl c.w m⟩ ⟨_,by omega⟩
        simp only [u909,u914,u908,u907,u904,Nat.mod_mod] at hh ⊢
        exact hh
    · intro h;exact absurd h (by decide +kernel)
theorem k912 : flashAttention[912]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨495⟩, ⟨496⟩, ⟨523⟩, ⟨524⟩] ⟨⟨861⟩, 8192⟩) := rfl
theorem site912 (r : Reach c 912 s) (h : Bound c gx gy) : Site c gx gy 912 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨495⟩, ⟨496⟩, ⟨523⟩, ⟨524⟩] ⟨⟨861⟩, 8192⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r909 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits912 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro _
        have hv : ∀ t : Fin 128, ∀ j : Fin 2, (u909 p0 0 0 0 t.val j.val + 8192).toNat < 65536 := by decide +kernel
        have hh : (u909 p0 0 0 0 (tid c.w m) ((cnt s).toNat%2) + 8192).toNat < 65536 :=
          hv ⟨_,tl c.w m⟩ ⟨_,by omega⟩
        simp only [u909,u914,u908,u907,u904,Nat.mod_mod] at hh ⊢
        exact hh
    · intro h;exact absurd h (by decide +kernel)
theorem k913 : flashAttention[913]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨607⟩, ⟨608⟩, ⟨627⟩, ⟨628⟩] ⟨⟨861⟩, 8320⟩) := rfl
theorem site913 (r : Reach c 913 s) (h : Bound c gx gy) : Site c gx gy 913 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨607⟩, ⟨608⟩, ⟨627⟩, ⟨628⟩] ⟨⟨861⟩, 8320⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r909 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits913 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro _
        have hv : ∀ t : Fin 128, ∀ j : Fin 2, (u909 p0 0 0 0 t.val j.val + 8320).toNat < 65536 := by decide +kernel
        have hh : (u909 p0 0 0 0 (tid c.w m) ((cnt s).toNat%2) + 8320).toNat < 65536 :=
          hv ⟨_,tl c.w m⟩ ⟨_,by omega⟩
        simp only [u909,u914,u908,u907,u904,Nat.mod_mod] at hh ⊢
        exact hh
    · intro h;exact absurd h (by decide +kernel)
theorem k915 : flashAttention[915]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨565⟩, ⟨566⟩, ⟨585⟩, ⟨586⟩] ⟨⟨862⟩, 0⟩) := rfl
theorem site915 (r : Reach c 915 s) (h : Bound c gx gy) : Site c gx gy 915 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨565⟩, ⟨566⟩, ⟨585⟩, ⟨586⟩] ⟨⟨862⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r914 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits915 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro _
        have hv : ∀ t : Fin 128, ∀ j : Fin 2, (u914 p0 0 0 0 t.val j.val + 0).toNat < 65536 := by decide +kernel
        have hh : (u914 p0 0 0 0 (tid c.w m) ((cnt s).toNat%2) + 0).toNat < 65536 :=
          hv ⟨_,tl c.w m⟩ ⟨_,by omega⟩
        simp only [u909,u914,u908,u907,u904,Nat.mod_mod] at hh ⊢
        exact hh
    · intro h;exact absurd h (by decide +kernel)
theorem k916 : flashAttention[916]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨645⟩, ⟨646⟩, ⟨665⟩, ⟨666⟩] ⟨⟨862⟩, 128⟩) := rfl
theorem site916 (r : Reach c 916 s) (h : Bound c gx gy) : Site c gx gy 916 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨645⟩, ⟨646⟩, ⟨665⟩, ⟨666⟩] ⟨⟨862⟩, 128⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r914 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits916 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro _
        have hv : ∀ t : Fin 128, ∀ j : Fin 2, (u914 p0 0 0 0 t.val j.val + 128).toNat < 65536 := by decide +kernel
        have hh : (u914 p0 0 0 0 (tid c.w m) ((cnt s).toNat%2) + 128).toNat < 65536 :=
          hv ⟨_,tl c.w m⟩ ⟨_,by omega⟩
        simp only [u909,u914,u908,u907,u904,Nat.mod_mod] at hh ⊢
        exact hh
    · intro h;exact absurd h (by decide +kernel)
theorem k917 : flashAttention[917]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨567⟩, ⟨568⟩, ⟨587⟩, ⟨588⟩] ⟨⟨862⟩, 8192⟩) := rfl
theorem site917 (r : Reach c 917 s) (h : Bound c gx gy) : Site c gx gy 917 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨567⟩, ⟨568⟩, ⟨587⟩, ⟨588⟩] ⟨⟨862⟩, 8192⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r914 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits917 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro _
        have hv : ∀ t : Fin 128, ∀ j : Fin 2, (u914 p0 0 0 0 t.val j.val + 8192).toNat < 65536 := by decide +kernel
        have hh : (u914 p0 0 0 0 (tid c.w m) ((cnt s).toNat%2) + 8192).toNat < 65536 :=
          hv ⟨_,tl c.w m⟩ ⟨_,by omega⟩
        simp only [u909,u914,u908,u907,u904,Nat.mod_mod] at hh ⊢
        exact hh
    · intro h;exact absurd h (by decide +kernel)
theorem k918 : flashAttention[918]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨647⟩, ⟨648⟩, ⟨667⟩, ⟨668⟩] ⟨⟨862⟩, 8320⟩) := rfl
theorem site918 (r : Reach c 918 s) (h : Bound c gx gy) : Site c gx gy 918 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨647⟩, ⟨648⟩, ⟨667⟩, ⟨668⟩] ⟨⟨862⟩, 8320⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r914 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits918 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro _
        have hv : ∀ t : Fin 128, ∀ j : Fin 2, (u914 p0 0 0 0 t.val j.val + 8320).toNat < 65536 := by decide +kernel
        have hh : (u914 p0 0 0 0 (tid c.w m) ((cnt s).toNat%2) + 8320).toNat < 65536 :=
          hv ⟨_,tl c.w m⟩ ⟨_,by omega⟩
        simp only [u909,u914,u908,u907,u904,Nat.mod_mod] at hh ⊢
        exact hh
    · intro h;exact absurd h (by decide +kernel)
theorem k923 : flashAttention[923]? = some (st_shared_v4_b32 ⟨⟨17⟩, 65536⟩ #v[⟨866⟩, ⟨865⟩, ⟨864⟩, ⟨863⟩]) := rfl
theorem site923 (r : Reach c 923 s) (h : Bound c gx gy) : Site c gx gy 923 s (st_shared_v4_b32 ⟨⟨17⟩, 65536⟩ #v[⟨866⟩, ⟨865⟩, ⟨864⟩, ⟨863⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r157 r (by decide) l]
      exact fits923 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k928 : flashAttention[928]? = some (st_shared_v4_b32 ⟨⟨17⟩, 67584⟩ #v[⟨870⟩, ⟨869⟩, ⟨868⟩, ⟨867⟩]) := rfl
theorem site928 (r : Reach c 928 s) (h : Bound c gx gy) : Site c gx gy 928 s (st_shared_v4_b32 ⟨⟨17⟩, 67584⟩ #v[⟨870⟩, ⟨869⟩, ⟨868⟩, ⟨867⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r157 r (by decide) l]
      exact fits928 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k933 : flashAttention[933]? = some (st_shared_v4_b32 ⟨⟨17⟩, 69632⟩ #v[⟨874⟩, ⟨873⟩, ⟨872⟩, ⟨871⟩]) := rfl
theorem site933 (r : Reach c 933 s) (h : Bound c gx gy) : Site c gx gy 933 s (st_shared_v4_b32 ⟨⟨17⟩, 69632⟩ #v[⟨874⟩, ⟨873⟩, ⟨872⟩, ⟨871⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r157 r (by decide) l]
      exact fits933 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k938 : flashAttention[938]? = some (st_shared_v4_b32 ⟨⟨17⟩, 71680⟩ #v[⟨878⟩, ⟨877⟩, ⟨876⟩, ⟨875⟩]) := rfl
theorem site938 (r : Reach c 938 s) (h : Bound c gx gy) : Site c gx gy 938 s (st_shared_v4_b32 ⟨⟨17⟩, 71680⟩ #v[⟨878⟩, ⟨877⟩, ⟨876⟩, ⟨875⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r157 r (by decide) l]
      exact fits938 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k943 : flashAttention[943]? = some (st_shared_v4_b32 ⟨⟨17⟩, 73728⟩ #v[⟨882⟩, ⟨881⟩, ⟨880⟩, ⟨879⟩]) := rfl
theorem site943 (r : Reach c 943 s) (h : Bound c gx gy) : Site c gx gy 943 s (st_shared_v4_b32 ⟨⟨17⟩, 73728⟩ #v[⟨882⟩, ⟨881⟩, ⟨880⟩, ⟨879⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r157 r (by decide) l]
      exact fits943 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k948 : flashAttention[948]? = some (st_shared_v4_b32 ⟨⟨17⟩, 75776⟩ #v[⟨886⟩, ⟨885⟩, ⟨884⟩, ⟨883⟩]) := rfl
theorem site948 (r : Reach c 948 s) (h : Bound c gx gy) : Site c gx gy 948 s (st_shared_v4_b32 ⟨⟨17⟩, 75776⟩ #v[⟨886⟩, ⟨885⟩, ⟨884⟩, ⟨883⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r157 r (by decide) l]
      exact fits948 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k953 : flashAttention[953]? = some (st_shared_v4_b32 ⟨⟨17⟩, 77824⟩ #v[⟨890⟩, ⟨889⟩, ⟨888⟩, ⟨887⟩]) := rfl
theorem site953 (r : Reach c 953 s) (h : Bound c gx gy) : Site c gx gy 953 s (st_shared_v4_b32 ⟨⟨17⟩, 77824⟩ #v[⟨890⟩, ⟨889⟩, ⟨888⟩, ⟨887⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r157 r (by decide) l]
      exact fits953 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k958 : flashAttention[958]? = some (st_shared_v4_b32 ⟨⟨17⟩, 79872⟩ #v[⟨894⟩, ⟨893⟩, ⟨892⟩, ⟨891⟩]) := rfl
theorem site958 (r : Reach c 958 s) (h : Bound c gx gy) : Site c gx gy 958 s (st_shared_v4_b32 ⟨⟨17⟩, 79872⟩ #v[⟨894⟩, ⟨893⟩, ⟨892⟩, ⟨891⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r157 r (by decide) l]
      exact fits958 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k960 : flashAttention[960]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨489⟩, ⟨490⟩, ⟨491⟩, ⟨492⟩] ⟨⟨21⟩, 0⟩) := rfl
theorem site960 (r : Reach c 960 s) (h : Bound c gx gy) : Site c gx gy 960 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨489⟩, ⟨490⟩, ⟨491⟩, ⟨492⟩] ⟨⟨21⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r456 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits960 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits960 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k961 : flashAttention[961]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨601⟩, ⟨602⟩, ⟨603⟩, ⟨604⟩] ⟨⟨22⟩, 0⟩) := rfl
theorem site961 (r : Reach c 961 s) (h : Bound c gx gy) : Site c gx gy 961 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨601⟩, ⟨602⟩, ⟨603⟩, ⟨604⟩] ⟨⟨22⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r457 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits961 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits961 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k962 : flashAttention[962]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨497⟩, ⟨498⟩, ⟨499⟩, ⟨500⟩] ⟨⟨23⟩, 0⟩) := rfl
theorem site962 (r : Reach c 962 s) (h : Bound c gx gy) : Site c gx gy 962 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨497⟩, ⟨498⟩, ⟨499⟩, ⟨500⟩] ⟨⟨23⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r458 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits962 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits962 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k963 : flashAttention[963]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨609⟩, ⟨610⟩, ⟨611⟩, ⟨612⟩] ⟨⟨24⟩, 0⟩) := rfl
theorem site963 (r : Reach c 963 s) (h : Bound c gx gy) : Site c gx gy 963 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨609⟩, ⟨610⟩, ⟨611⟩, ⟨612⟩] ⟨⟨24⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r459 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits963 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits963 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k964 : flashAttention[964]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨501⟩, ⟨502⟩, ⟨503⟩, ⟨504⟩] ⟨⟨25⟩, 0⟩) := rfl
theorem site964 (r : Reach c 964 s) (h : Bound c gx gy) : Site c gx gy 964 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨501⟩, ⟨502⟩, ⟨503⟩, ⟨504⟩] ⟨⟨25⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r460 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits964 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits964 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)

end FA
--- AGENT
