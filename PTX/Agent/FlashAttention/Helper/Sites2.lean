import Agent.FlashAttention.Helper.Sites1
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
theorem k965 : flashAttention[965]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨613⟩, ⟨614⟩, ⟨615⟩, ⟨616⟩] ⟨⟨26⟩, 0⟩) := rfl
theorem site965 (r : Reach c 965 s) (h : Bound c gx gy) : Site c gx gy 965 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨613⟩, ⟨614⟩, ⟨615⟩, ⟨616⟩] ⟨⟨26⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r461 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits965 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits965 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k966 : flashAttention[966]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨505⟩, ⟨506⟩, ⟨507⟩, ⟨508⟩] ⟨⟨27⟩, 0⟩) := rfl
theorem site966 (r : Reach c 966 s) (h : Bound c gx gy) : Site c gx gy 966 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨505⟩, ⟨506⟩, ⟨507⟩, ⟨508⟩] ⟨⟨27⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r462 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits966 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits966 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k967 : flashAttention[967]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨617⟩, ⟨618⟩, ⟨619⟩, ⟨620⟩] ⟨⟨28⟩, 0⟩) := rfl
theorem site967 (r : Reach c 967 s) (h : Bound c gx gy) : Site c gx gy 967 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨617⟩, ⟨618⟩, ⟨619⟩, ⟨620⟩] ⟨⟨28⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r463 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits967 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits967 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k968 : flashAttention[968]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨513⟩, ⟨514⟩, ⟨515⟩, ⟨516⟩] ⟨⟨29⟩, 0⟩) := rfl
theorem site968 (r : Reach c 968 s) (h : Bound c gx gy) : Site c gx gy 968 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨513⟩, ⟨514⟩, ⟨515⟩, ⟨516⟩] ⟨⟨29⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r466 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits968 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits968 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k969 : flashAttention[969]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨621⟩, ⟨622⟩, ⟨623⟩, ⟨624⟩] ⟨⟨30⟩, 0⟩) := rfl
theorem site969 (r : Reach c 969 s) (h : Bound c gx gy) : Site c gx gy 969 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨621⟩, ⟨622⟩, ⟨623⟩, ⟨624⟩] ⟨⟨30⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r467 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits969 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits969 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k970 : flashAttention[970]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨529⟩, ⟨530⟩, ⟨531⟩, ⟨532⟩] ⟨⟨31⟩, 0⟩) := rfl
theorem site970 (r : Reach c 970 s) (h : Bound c gx gy) : Site c gx gy 970 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨529⟩, ⟨530⟩, ⟨531⟩, ⟨532⟩] ⟨⟨31⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r468 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits970 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits970 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k971 : flashAttention[971]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨629⟩, ⟨630⟩, ⟨631⟩, ⟨632⟩] ⟨⟨32⟩, 0⟩) := rfl
theorem site971 (r : Reach c 971 s) (h : Bound c gx gy) : Site c gx gy 971 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨629⟩, ⟨630⟩, ⟨631⟩, ⟨632⟩] ⟨⟨32⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r469 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits971 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits971 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k972 : flashAttention[972]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨541⟩, ⟨542⟩, ⟨543⟩, ⟨544⟩] ⟨⟨33⟩, 0⟩) := rfl
theorem site972 (r : Reach c 972 s) (h : Bound c gx gy) : Site c gx gy 972 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨541⟩, ⟨542⟩, ⟨543⟩, ⟨544⟩] ⟨⟨33⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r470 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits972 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits972 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k973 : flashAttention[973]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨633⟩, ⟨634⟩, ⟨635⟩, ⟨636⟩] ⟨⟨34⟩, 0⟩) := rfl
theorem site973 (r : Reach c 973 s) (h : Bound c gx gy) : Site c gx gy 973 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨633⟩, ⟨634⟩, ⟨635⟩, ⟨636⟩] ⟨⟨34⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r471 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits973 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits973 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k974 : flashAttention[974]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨553⟩, ⟨554⟩, ⟨555⟩, ⟨556⟩] ⟨⟨35⟩, 0⟩) := rfl
theorem site974 (r : Reach c 974 s) (h : Bound c gx gy) : Site c gx gy 974 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨553⟩, ⟨554⟩, ⟨555⟩, ⟨556⟩] ⟨⟨35⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r472 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits974 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits974 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k975 : flashAttention[975]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨637⟩, ⟨638⟩, ⟨639⟩, ⟨640⟩] ⟨⟨36⟩, 0⟩) := rfl
theorem site975 (r : Reach c 975 s) (h : Bound c gx gy) : Site c gx gy 975 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨637⟩, ⟨638⟩, ⟨639⟩, ⟨640⟩] ⟨⟨36⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r473 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits975 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits975 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k976 : flashAttention[976]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨561⟩, ⟨562⟩, ⟨563⟩, ⟨564⟩] ⟨⟨37⟩, 0⟩) := rfl
theorem site976 (r : Reach c 976 s) (h : Bound c gx gy) : Site c gx gy 976 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨561⟩, ⟨562⟩, ⟨563⟩, ⟨564⟩] ⟨⟨37⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r476 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits976 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits976 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k977 : flashAttention[977]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨641⟩, ⟨642⟩, ⟨643⟩, ⟨644⟩] ⟨⟨38⟩, 0⟩) := rfl
theorem site977 (r : Reach c 977 s) (h : Bound c gx gy) : Site c gx gy 977 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨641⟩, ⟨642⟩, ⟨643⟩, ⟨644⟩] ⟨⟨38⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r477 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits977 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits977 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k978 : flashAttention[978]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨569⟩, ⟨570⟩, ⟨571⟩, ⟨572⟩] ⟨⟨39⟩, 0⟩) := rfl
theorem site978 (r : Reach c 978 s) (h : Bound c gx gy) : Site c gx gy 978 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨569⟩, ⟨570⟩, ⟨571⟩, ⟨572⟩] ⟨⟨39⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r478 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits978 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits978 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k979 : flashAttention[979]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨649⟩, ⟨650⟩, ⟨651⟩, ⟨652⟩] ⟨⟨40⟩, 0⟩) := rfl
theorem site979 (r : Reach c 979 s) (h : Bound c gx gy) : Site c gx gy 979 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨649⟩, ⟨650⟩, ⟨651⟩, ⟨652⟩] ⟨⟨40⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r479 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits979 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits979 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k980 : flashAttention[980]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨573⟩, ⟨574⟩, ⟨575⟩, ⟨576⟩] ⟨⟨41⟩, 0⟩) := rfl
theorem site980 (r : Reach c 980 s) (h : Bound c gx gy) : Site c gx gy 980 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨573⟩, ⟨574⟩, ⟨575⟩, ⟨576⟩] ⟨⟨41⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r480 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits980 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits980 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k981 : flashAttention[981]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨653⟩, ⟨654⟩, ⟨655⟩, ⟨656⟩] ⟨⟨42⟩, 0⟩) := rfl
theorem site981 (r : Reach c 981 s) (h : Bound c gx gy) : Site c gx gy 981 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨653⟩, ⟨654⟩, ⟨655⟩, ⟨656⟩] ⟨⟨42⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r481 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits981 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits981 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k982 : flashAttention[982]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨577⟩, ⟨578⟩, ⟨579⟩, ⟨580⟩] ⟨⟨43⟩, 0⟩) := rfl
theorem site982 (r : Reach c 982 s) (h : Bound c gx gy) : Site c gx gy 982 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨577⟩, ⟨578⟩, ⟨579⟩, ⟨580⟩] ⟨⟨43⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r482 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits982 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits982 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k983 : flashAttention[983]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨657⟩, ⟨658⟩, ⟨659⟩, ⟨660⟩] ⟨⟨44⟩, 0⟩) := rfl
theorem site983 (r : Reach c 983 s) (h : Bound c gx gy) : Site c gx gy 983 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨657⟩, ⟨658⟩, ⟨659⟩, ⟨660⟩] ⟨⟨44⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r483 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits983 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits983 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k984 : flashAttention[984]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨581⟩, ⟨582⟩, ⟨583⟩, ⟨584⟩] ⟨⟨45⟩, 0⟩) := rfl
theorem site984 (r : Reach c 984 s) (h : Bound c gx gy) : Site c gx gy 984 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨581⟩, ⟨582⟩, ⟨583⟩, ⟨584⟩] ⟨⟨45⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r486 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits984 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits984 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k985 : flashAttention[985]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨661⟩, ⟨662⟩, ⟨663⟩, ⟨664⟩] ⟨⟨46⟩, 0⟩) := rfl
theorem site985 (r : Reach c 985 s) (h : Bound c gx gy) : Site c gx gy 985 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨661⟩, ⟨662⟩, ⟨663⟩, ⟨664⟩] ⟨⟨46⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r487 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits985 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits985 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k986 : flashAttention[986]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨589⟩, ⟨590⟩, ⟨591⟩, ⟨592⟩] ⟨⟨47⟩, 0⟩) := rfl
theorem site986 (r : Reach c 986 s) (h : Bound c gx gy) : Site c gx gy 986 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨589⟩, ⟨590⟩, ⟨591⟩, ⟨592⟩] ⟨⟨47⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r488 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits986 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits986 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k987 : flashAttention[987]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨669⟩, ⟨670⟩, ⟨671⟩, ⟨672⟩] ⟨⟨48⟩, 0⟩) := rfl
theorem site987 (r : Reach c 987 s) (h : Bound c gx gy) : Site c gx gy 987 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨669⟩, ⟨670⟩, ⟨671⟩, ⟨672⟩] ⟨⟨48⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r489 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits987 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits987 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k988 : flashAttention[988]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨593⟩, ⟨594⟩, ⟨595⟩, ⟨596⟩] ⟨⟨49⟩, 0⟩) := rfl
theorem site988 (r : Reach c 988 s) (h : Bound c gx gy) : Site c gx gy 988 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨593⟩, ⟨594⟩, ⟨595⟩, ⟨596⟩] ⟨⟨49⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r490 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits988 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits988 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k989 : flashAttention[989]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨673⟩, ⟨674⟩, ⟨675⟩, ⟨676⟩] ⟨⟨50⟩, 0⟩) := rfl
theorem site989 (r : Reach c 989 s) (h : Bound c gx gy) : Site c gx gy 989 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨673⟩, ⟨674⟩, ⟨675⟩, ⟨676⟩] ⟨⟨50⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r491 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits989 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits989 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k990 : flashAttention[990]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨597⟩, ⟨598⟩, ⟨599⟩, ⟨600⟩] ⟨⟨51⟩, 0⟩) := rfl
theorem site990 (r : Reach c 990 s) (h : Bound c gx gy) : Site c gx gy 990 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨597⟩, ⟨598⟩, ⟨599⟩, ⟨600⟩] ⟨⟨51⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r492 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits990 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits990 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k991 : flashAttention[991]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨677⟩, ⟨678⟩, ⟨679⟩, ⟨680⟩] ⟨⟨52⟩, 0⟩) := rfl
theorem site991 (r : Reach c 991 s) (h : Bound c gx gy) : Site c gx gy 991 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨677⟩, ⟨678⟩, ⟨679⟩, ⟨680⟩] ⟨⟨52⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r493 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits991 c _ (cnt s).toNat (tl _ _)
      · right;refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
        have hf := fits991 c _ (cnt s).toNat (tl c.w m)
        rcases hf.2.2.2 with ⟨_,_,⟨hf,_⟩|⟨hf,_⟩⟩|⟨hf,_⟩
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exact hf
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1145 : flashAttention[1145]? = some (st_shared_v4_b32 ⟨⟨53⟩, 65536⟩ #v[⟨922⟩, ⟨926⟩, ⟨930⟩, ⟨934⟩]) := rfl
theorem site1145 (r : Reach c 1145 s) (h : Bound c gx gy) : Site c gx gy 1145 s (st_shared_v4_b32 ⟨⟨53⟩, 65536⟩ #v[⟨922⟩, ⟨926⟩, ⟨930⟩, ⟨934⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ ?_
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r500 r (by decide) l]
      exact fits1145 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
  · intro _ l m hh x y hx hy
    simp only [Instr.accesses,List.mem_singleton] at hx hy;subst x y
    exact ⟨rfl,rfl,equalStore1145 r l m hh⟩
theorem k1147 : flashAttention[1147]? = some (ld_shared_v4_b32 #v[⟨951⟩, ⟨952⟩, ⟨953⟩, ⟨954⟩] ⟨⟨54⟩, 65536⟩) := rfl
theorem site1147 (r : Reach c 1147 s) (h : Bound c gx gy) : Site c gx gy 1147 s (ld_shared_v4_b32 #v[⟨951⟩, ⟨952⟩, ⟨953⟩, ⟨954⟩] ⟨⟨54⟩, 65536⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r503 r (by decide) l]
      exact fits1147 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1149 : flashAttention[1149]? = some (st_shared_v4_b32 ⟨⟨53⟩, 65536⟩ #v[⟨938⟩, ⟨942⟩, ⟨946⟩, ⟨950⟩]) := rfl
theorem site1149 (r : Reach c 1149 s) (h : Bound c gx gy) : Site c gx gy 1149 s (st_shared_v4_b32 ⟨⟨53⟩, 65536⟩ #v[⟨938⟩, ⟨942⟩, ⟨946⟩, ⟨950⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ ?_
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r500 r (by decide) l]
      exact fits1149 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
  · intro _ l m hh x y hx hy
    simp only [Instr.accesses,List.mem_singleton] at hx hy;subst x y
    exact ⟨rfl,rfl,equalStore1149 r l m hh⟩
theorem k1151 : flashAttention[1151]? = some (ld_shared_v4_b32 #v[⟨955⟩, ⟨956⟩, ⟨957⟩, ⟨958⟩] ⟨⟨54⟩, 65536⟩) := rfl
theorem site1151 (r : Reach c 1151 s) (h : Bound c gx gy) : Site c gx gy 1151 s (ld_shared_v4_b32 #v[⟨955⟩, ⟨956⟩, ⟨957⟩, ⟨958⟩] ⟨⟨54⟩, 65536⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r503 r (by decide) l]
      exact fits1151 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1338 : flashAttention[1338]? = some (st_shared_b32 ⟨⟨55⟩, 65536⟩ (.reg ⟨1071⟩)) := rfl
theorem site1338 (r : Reach c 1338 s) (h : Bound c gx gy) : Site c gx gy 1338 s (st_shared_b32 ⟨⟨55⟩, 65536⟩ (.reg ⟨1071⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r511 r (by decide) l]
      exact fits1338 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1340 : flashAttention[1340]? = some (st_shared_b32 ⟨⟨55⟩, 66560⟩ (.reg ⟨1072⟩)) := rfl
theorem site1340 (r : Reach c 1340 s) (h : Bound c gx gy) : Site c gx gy 1340 s (st_shared_b32 ⟨⟨55⟩, 66560⟩ (.reg ⟨1072⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r511 r (by decide) l]
      exact fits1340 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1342 : flashAttention[1342]? = some (st_shared_b32 ⟨⟨55⟩, 67584⟩ (.reg ⟨1073⟩)) := rfl
theorem site1342 (r : Reach c 1342 s) (h : Bound c gx gy) : Site c gx gy 1342 s (st_shared_b32 ⟨⟨55⟩, 67584⟩ (.reg ⟨1073⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r511 r (by decide) l]
      exact fits1342 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1344 : flashAttention[1344]? = some (st_shared_b32 ⟨⟨55⟩, 68608⟩ (.reg ⟨1074⟩)) := rfl
theorem site1344 (r : Reach c 1344 s) (h : Bound c gx gy) : Site c gx gy 1344 s (st_shared_b32 ⟨⟨55⟩, 68608⟩ (.reg ⟨1074⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r511 r (by decide) l]
      exact fits1344 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1346 : flashAttention[1346]? = some (st_shared_b32 ⟨⟨55⟩, 69632⟩ (.reg ⟨1075⟩)) := rfl
theorem site1346 (r : Reach c 1346 s) (h : Bound c gx gy) : Site c gx gy 1346 s (st_shared_b32 ⟨⟨55⟩, 69632⟩ (.reg ⟨1075⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r511 r (by decide) l]
      exact fits1346 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1348 : flashAttention[1348]? = some (st_shared_b32 ⟨⟨55⟩, 70656⟩ (.reg ⟨1076⟩)) := rfl
theorem site1348 (r : Reach c 1348 s) (h : Bound c gx gy) : Site c gx gy 1348 s (st_shared_b32 ⟨⟨55⟩, 70656⟩ (.reg ⟨1076⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r511 r (by decide) l]
      exact fits1348 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1350 : flashAttention[1350]? = some (st_shared_b32 ⟨⟨55⟩, 71680⟩ (.reg ⟨1077⟩)) := rfl
theorem site1350 (r : Reach c 1350 s) (h : Bound c gx gy) : Site c gx gy 1350 s (st_shared_b32 ⟨⟨55⟩, 71680⟩ (.reg ⟨1077⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r511 r (by decide) l]
      exact fits1350 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1352 : flashAttention[1352]? = some (st_shared_b32 ⟨⟨55⟩, 72704⟩ (.reg ⟨1078⟩)) := rfl
theorem site1352 (r : Reach c 1352 s) (h : Bound c gx gy) : Site c gx gy 1352 s (st_shared_b32 ⟨⟨55⟩, 72704⟩ (.reg ⟨1078⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r511 r (by decide) l]
      exact fits1352 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1354 : flashAttention[1354]? = some (st_shared_b32 ⟨⟨56⟩, 65536⟩ (.reg ⟨1079⟩)) := rfl
theorem site1354 (r : Reach c 1354 s) (h : Bound c gx gy) : Site c gx gy 1354 s (st_shared_b32 ⟨⟨56⟩, 65536⟩ (.reg ⟨1079⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r513 r (by decide) l]
      exact fits1354 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1356 : flashAttention[1356]? = some (st_shared_b32 ⟨⟨56⟩, 66560⟩ (.reg ⟨1080⟩)) := rfl
theorem site1356 (r : Reach c 1356 s) (h : Bound c gx gy) : Site c gx gy 1356 s (st_shared_b32 ⟨⟨56⟩, 66560⟩ (.reg ⟨1080⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r513 r (by decide) l]
      exact fits1356 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1358 : flashAttention[1358]? = some (st_shared_b32 ⟨⟨56⟩, 67584⟩ (.reg ⟨1081⟩)) := rfl
theorem site1358 (r : Reach c 1358 s) (h : Bound c gx gy) : Site c gx gy 1358 s (st_shared_b32 ⟨⟨56⟩, 67584⟩ (.reg ⟨1081⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r513 r (by decide) l]
      exact fits1358 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1360 : flashAttention[1360]? = some (st_shared_b32 ⟨⟨56⟩, 68608⟩ (.reg ⟨1082⟩)) := rfl
theorem site1360 (r : Reach c 1360 s) (h : Bound c gx gy) : Site c gx gy 1360 s (st_shared_b32 ⟨⟨56⟩, 68608⟩ (.reg ⟨1082⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r513 r (by decide) l]
      exact fits1360 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1362 : flashAttention[1362]? = some (st_shared_b32 ⟨⟨56⟩, 69632⟩ (.reg ⟨1083⟩)) := rfl
theorem site1362 (r : Reach c 1362 s) (h : Bound c gx gy) : Site c gx gy 1362 s (st_shared_b32 ⟨⟨56⟩, 69632⟩ (.reg ⟨1083⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r513 r (by decide) l]
      exact fits1362 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1364 : flashAttention[1364]? = some (st_shared_b32 ⟨⟨56⟩, 70656⟩ (.reg ⟨1084⟩)) := rfl
theorem site1364 (r : Reach c 1364 s) (h : Bound c gx gy) : Site c gx gy 1364 s (st_shared_b32 ⟨⟨56⟩, 70656⟩ (.reg ⟨1084⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r513 r (by decide) l]
      exact fits1364 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1366 : flashAttention[1366]? = some (st_shared_b32 ⟨⟨56⟩, 71680⟩ (.reg ⟨1085⟩)) := rfl
theorem site1366 (r : Reach c 1366 s) (h : Bound c gx gy) : Site c gx gy 1366 s (st_shared_b32 ⟨⟨56⟩, 71680⟩ (.reg ⟨1085⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r513 r (by decide) l]
      exact fits1366 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1368 : flashAttention[1368]? = some (st_shared_b32 ⟨⟨56⟩, 72704⟩ (.reg ⟨1086⟩)) := rfl
theorem site1368 (r : Reach c 1368 s) (h : Bound c gx gy) : Site c gx gy 1368 s (st_shared_b32 ⟨⟨56⟩, 72704⟩ (.reg ⟨1086⟩)) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,4,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r513 r (by decide) l]
      exact fits1368 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1370 : flashAttention[1370]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨681⟩, ⟨682⟩, ⟨683⟩, ⟨684⟩] ⟨⟨57⟩, 0⟩) := rfl
theorem site1370 (r : Reach c 1370 s) (h : Bound c gx gy) : Site c gx gy 1370 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨681⟩, ⟨682⟩, ⟨683⟩, ⟨684⟩] ⟨⟨57⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r518 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1370 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1371 : flashAttention[1371]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨693⟩, ⟨694⟩, ⟨695⟩, ⟨696⟩] ⟨⟨58⟩, 0⟩) := rfl
theorem site1371 (r : Reach c 1371 s) (h : Bound c gx gy) : Site c gx gy 1371 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨693⟩, ⟨694⟩, ⟨695⟩, ⟨696⟩] ⟨⟨58⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r519 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1371 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1372 : flashAttention[1372]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨697⟩, ⟨698⟩, ⟨699⟩, ⟨700⟩] ⟨⟨59⟩, 0⟩) := rfl
theorem site1372 (r : Reach c 1372 s) (h : Bound c gx gy) : Site c gx gy 1372 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨697⟩, ⟨698⟩, ⟨699⟩, ⟨700⟩] ⟨⟨59⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r520 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1372 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)

end FA
--- AGENT
