import Agent.FlashAttention.Helper.Sites2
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
theorem k1373 : flashAttention[1373]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨701⟩, ⟨702⟩, ⟨703⟩, ⟨704⟩] ⟨⟨60⟩, 0⟩) := rfl
theorem site1373 (r : Reach c 1373 s) (h : Bound c gx gy) : Site c gx gy 1373 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨701⟩, ⟨702⟩, ⟨703⟩, ⟨704⟩] ⟨⟨60⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r521 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1373 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1374 : flashAttention[1374]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨709⟩, ⟨710⟩, ⟨711⟩, ⟨712⟩] ⟨⟨61⟩, 0⟩) := rfl
theorem site1374 (r : Reach c 1374 s) (h : Bound c gx gy) : Site c gx gy 1374 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨709⟩, ⟨710⟩, ⟨711⟩, ⟨712⟩] ⟨⟨61⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r524 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1374 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1375 : flashAttention[1375]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨737⟩, ⟨738⟩, ⟨739⟩, ⟨740⟩] ⟨⟨62⟩, 0⟩) := rfl
theorem site1375 (r : Reach c 1375 s) (h : Bound c gx gy) : Site c gx gy 1375 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨737⟩, ⟨738⟩, ⟨739⟩, ⟨740⟩] ⟨⟨62⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r525 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1375 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1376 : flashAttention[1376]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨757⟩, ⟨758⟩, ⟨759⟩, ⟨760⟩] ⟨⟨63⟩, 0⟩) := rfl
theorem site1376 (r : Reach c 1376 s) (h : Bound c gx gy) : Site c gx gy 1376 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨757⟩, ⟨758⟩, ⟨759⟩, ⟨760⟩] ⟨⟨63⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r526 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1376 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1377 : flashAttention[1377]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨777⟩, ⟨778⟩, ⟨779⟩, ⟨780⟩] ⟨⟨64⟩, 0⟩) := rfl
theorem site1377 (r : Reach c 1377 s) (h : Bound c gx gy) : Site c gx gy 1377 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨777⟩, ⟨778⟩, ⟨779⟩, ⟨780⟩] ⟨⟨64⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r527 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1377 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1378 : flashAttention[1378]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨793⟩, ⟨794⟩, ⟨795⟩, ⟨796⟩] ⟨⟨65⟩, 0⟩) := rfl
theorem site1378 (r : Reach c 1378 s) (h : Bound c gx gy) : Site c gx gy 1378 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨793⟩, ⟨794⟩, ⟨795⟩, ⟨796⟩] ⟨⟨65⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r530 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1378 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1379 : flashAttention[1379]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨805⟩, ⟨806⟩, ⟨807⟩, ⟨808⟩] ⟨⟨66⟩, 0⟩) := rfl
theorem site1379 (r : Reach c 1379 s) (h : Bound c gx gy) : Site c gx gy 1379 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨805⟩, ⟨806⟩, ⟨807⟩, ⟨808⟩] ⟨⟨66⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r531 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1379 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1380 : flashAttention[1380]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨809⟩, ⟨810⟩, ⟨811⟩, ⟨812⟩] ⟨⟨67⟩, 0⟩) := rfl
theorem site1380 (r : Reach c 1380 s) (h : Bound c gx gy) : Site c gx gy 1380 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨809⟩, ⟨810⟩, ⟨811⟩, ⟨812⟩] ⟨⟨67⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r532 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1380 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1381 : flashAttention[1381]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨813⟩, ⟨814⟩, ⟨815⟩, ⟨816⟩] ⟨⟨68⟩, 0⟩) := rfl
theorem site1381 (r : Reach c 1381 s) (h : Bound c gx gy) : Site c gx gy 1381 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨813⟩, ⟨814⟩, ⟨815⟩, ⟨816⟩] ⟨⟨68⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r533 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1381 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1382 : flashAttention[1382]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨817⟩, ⟨818⟩, ⟨819⟩, ⟨820⟩] ⟨⟨69⟩, 0⟩) := rfl
theorem site1382 (r : Reach c 1382 s) (h : Bound c gx gy) : Site c gx gy 1382 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨817⟩, ⟨818⟩, ⟨819⟩, ⟨820⟩] ⟨⟨69⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r536 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1382 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1383 : flashAttention[1383]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨829⟩, ⟨830⟩, ⟨831⟩, ⟨832⟩] ⟨⟨70⟩, 0⟩) := rfl
theorem site1383 (r : Reach c 1383 s) (h : Bound c gx gy) : Site c gx gy 1383 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨829⟩, ⟨830⟩, ⟨831⟩, ⟨832⟩] ⟨⟨70⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r537 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1383 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1384 : flashAttention[1384]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨833⟩, ⟨834⟩, ⟨835⟩, ⟨836⟩] ⟨⟨71⟩, 0⟩) := rfl
theorem site1384 (r : Reach c 1384 s) (h : Bound c gx gy) : Site c gx gy 1384 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨833⟩, ⟨834⟩, ⟨835⟩, ⟨836⟩] ⟨⟨71⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r538 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1384 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1385 : flashAttention[1385]? = some (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨837⟩, ⟨838⟩, ⟨839⟩, ⟨840⟩] ⟨⟨72⟩, 0⟩) := rfl
theorem site1385 (r : Reach c 1385 s) (h : Bound c gx gy) : Site c gx gy 1385 s (ldmatrix_sync_aligned_m8n8_x4_shared_b16 #v[⟨837⟩, ⟨838⟩, ⟨839⟩, ⟨840⟩] ⟨⟨72⟩, 0⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r539 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1385 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1387 : flashAttention[1387]? = some (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨685⟩, ⟨686⟩, ⟨713⟩, ⟨714⟩] ⟨⟨1087⟩, 32768⟩) := rfl
theorem site1387 (r : Reach c 1387 s) (h : Bound c gx gy) : Site c gx gy 1387 s (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨685⟩, ⟨686⟩, ⟨713⟩, ⟨714⟩] ⟨⟨1087⟩, 32768⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r1386 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1387 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1388 : flashAttention[1388]? = some (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨797⟩, ⟨798⟩, ⟨821⟩, ⟨822⟩] ⟨⟨1087⟩, 40960⟩) := rfl
theorem site1388 (r : Reach c 1388 s) (h : Bound c gx gy) : Site c gx gy 1388 s (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨797⟩, ⟨798⟩, ⟨821⟩, ⟨822⟩] ⟨⟨1087⟩, 40960⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r1386 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1388 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1389 : flashAttention[1389]? = some (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨689⟩, ⟨690⟩, ⟨725⟩, ⟨726⟩] ⟨⟨1087⟩, 32896⟩) := rfl
theorem site1389 (r : Reach c 1389 s) (h : Bound c gx gy) : Site c gx gy 1389 s (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨689⟩, ⟨690⟩, ⟨725⟩, ⟨726⟩] ⟨⟨1087⟩, 32896⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r1386 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1389 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1390 : flashAttention[1390]? = some (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨801⟩, ⟨802⟩, ⟨825⟩, ⟨826⟩] ⟨⟨1087⟩, 41088⟩) := rfl
theorem site1390 (r : Reach c 1390 s) (h : Bound c gx gy) : Site c gx gy 1390 s (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨801⟩, ⟨802⟩, ⟨825⟩, ⟨826⟩] ⟨⟨1087⟩, 41088⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r1386 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1390 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1392 : flashAttention[1392]? = some (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨687⟩, ⟨688⟩, ⟨719⟩, ⟨720⟩] ⟨⟨1088⟩, 32768⟩) := rfl
theorem site1392 (r : Reach c 1392 s) (h : Bound c gx gy) : Site c gx gy 1392 s (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨687⟩, ⟨688⟩, ⟨719⟩, ⟨720⟩] ⟨⟨1088⟩, 32768⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r1391 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1392 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1393 : flashAttention[1393]? = some (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨799⟩, ⟨800⟩, ⟨823⟩, ⟨824⟩] ⟨⟨1088⟩, 40960⟩) := rfl
theorem site1393 (r : Reach c 1393 s) (h : Bound c gx gy) : Site c gx gy 1393 s (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨799⟩, ⟨800⟩, ⟨823⟩, ⟨824⟩] ⟨⟨1088⟩, 40960⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r1391 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1393 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1394 : flashAttention[1394]? = some (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨691⟩, ⟨692⟩, ⟨731⟩, ⟨732⟩] ⟨⟨1088⟩, 32896⟩) := rfl
theorem site1394 (r : Reach c 1394 s) (h : Bound c gx gy) : Site c gx gy 1394 s (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨691⟩, ⟨692⟩, ⟨731⟩, ⟨732⟩] ⟨⟨1088⟩, 32896⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r1391 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1394 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1395 : flashAttention[1395]? = some (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨803⟩, ⟨804⟩, ⟨827⟩, ⟨828⟩] ⟨⟨1088⟩, 41088⟩) := rfl
theorem site1395 (r : Reach c 1395 s) (h : Bound c gx gy) : Site c gx gy 1395 s (ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 #v[⟨803⟩, ⟨804⟩, ⟨827⟩, ⟨828⟩] ⟨⟨1088⟩, 41088⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    obtain ⟨m,rfl⟩ := matrix_mem _ _ _ hx
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r1391 r (by decide) m]
      apply read_fits (t := tid c.w m)
      · exact fits1395 c _ (cnt s).toNat (tl _ _)
      · left;decide +kernel
      · intro h; exact absurd h (by decide +kernel)
    · intro h;exact absurd h (by decide +kernel)
theorem k1517 : flashAttention[1517]? = some (st_shared_v4_b32 ⟨⟨53⟩, 65536⟩ #v[⟨1116⟩, ⟨1120⟩, ⟨1124⟩, ⟨1128⟩]) := rfl
theorem site1517 (r : Reach c 1517 s) (h : Bound c gx gy) : Site c gx gy 1517 s (st_shared_v4_b32 ⟨⟨53⟩, 65536⟩ #v[⟨1116⟩, ⟨1120⟩, ⟨1124⟩, ⟨1128⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ ?_
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r500 r (by decide) l]
      exact fits1517 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
  · intro _ l m hh x y hx hy
    simp only [Instr.accesses,List.mem_singleton] at hx hy;subst x y
    exact ⟨rfl,rfl,equalStore1517 r l m hh⟩
theorem k1519 : flashAttention[1519]? = some (ld_shared_v4_b32 #v[⟨1145⟩, ⟨1146⟩, ⟨1147⟩, ⟨1148⟩] ⟨⟨54⟩, 65536⟩) := rfl
theorem site1519 (r : Reach c 1519 s) (h : Bound c gx gy) : Site c gx gy 1519 s (ld_shared_v4_b32 #v[⟨1145⟩, ⟨1146⟩, ⟨1147⟩, ⟨1148⟩] ⟨⟨54⟩, 65536⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r503 r (by decide) l]
      exact fits1519 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1521 : flashAttention[1521]? = some (st_shared_v4_b32 ⟨⟨53⟩, 65536⟩ #v[⟨1132⟩, ⟨1136⟩, ⟨1140⟩, ⟨1144⟩]) := rfl
theorem site1521 (r : Reach c 1521 s) (h : Bound c gx gy) : Site c gx gy 1521 s (st_shared_v4_b32 ⟨⟨53⟩, 65536⟩ #v[⟨1132⟩, ⟨1136⟩, ⟨1140⟩, ⟨1144⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ ?_
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r500 r (by decide) l]
      exact fits1521 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
  · intro _ l m hh x y hx hy
    simp only [Instr.accesses,List.mem_singleton] at hx hy;subst x y
    exact ⟨rfl,rfl,equalStore1521 r l m hh⟩
theorem k1523 : flashAttention[1523]? = some (ld_shared_v4_b32 #v[⟨1149⟩, ⟨1150⟩, ⟨1151⟩, ⟨1152⟩] ⟨⟨54⟩, 65536⟩) := rfl
theorem site1523 (r : Reach c 1523 s) (h : Bound c gx gy) : Site c gx gy 1523 s (ld_shared_v4_b32 #v[⟨1149⟩, ⟨1150⟩, ⟨1151⟩, ⟨1152⟩] ⟨⟨54⟩, 65536⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r503 r (by decide) l]
      exact fits1523 c _ (cnt s).toNat (tl _ _)
    · intro _;simp only [Addr.read,r503 r (by decide) l]
      exact (show ∀ t : Fin 128, 65536 ≤ (u503 p0 0 0 0 t.val 0 + 65536).toNat by decide +kernel) ⟨_,tl c.w l⟩
theorem site1615 (r : Reach c 1615 s) (h : Bound c gx gy) : Site c gx gy 1615 s (cp_async_cg_shared_global ⟨⟨841⟩, 0⟩ ⟨⟨67⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1615 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1587 r (by decide) l,addzero]
    exact addr1587 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1617 (r : Reach c 1617 s) (h : Bound c gx gy) : Site c gx gy 1617 s (cp_async_cg_shared_global ⟨⟨843⟩, 0⟩ ⟨⟨68⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1617 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1588 r (by decide) l,addzero]
    exact addr1588 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1619 (r : Reach c 1619 s) (h : Bound c gx gy) : Site c gx gy 1619 s (cp_async_cg_shared_global ⟨⟨844⟩, 0⟩ ⟨⟨69⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1619 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1589 r (by decide) l,addzero]
    exact addr1589 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1621 (r : Reach c 1621 s) (h : Bound c gx gy) : Site c gx gy 1621 s (cp_async_cg_shared_global ⟨⟨845⟩, 0⟩ ⟨⟨70⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1621 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1590 r (by decide) l,addzero]
    exact addr1590 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1623 (r : Reach c 1623 s) (h : Bound c gx gy) : Site c gx gy 1623 s (cp_async_cg_shared_global ⟨⟨846⟩, 0⟩ ⟨⟨71⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1623 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1591 r (by decide) l,addzero]
    exact addr1591 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1625 (r : Reach c 1625 s) (h : Bound c gx gy) : Site c gx gy 1625 s (cp_async_cg_shared_global ⟨⟨847⟩, 0⟩ ⟨⟨72⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1625 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1592 r (by decide) l,addzero]
    exact addr1592 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1627 (r : Reach c 1627 s) (h : Bound c gx gy) : Site c gx gy 1627 s (cp_async_cg_shared_global ⟨⟨848⟩, 0⟩ ⟨⟨73⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1627 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1593 r (by decide) l,addzero]
    exact addr1593 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1629 (r : Reach c 1629 s) (h : Bound c gx gy) : Site c gx gy 1629 s (cp_async_cg_shared_global ⟨⟨849⟩, 0⟩ ⟨⟨74⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1629 (by decide +kernel) 1 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1594 r (by decide) l,addzero]
    exact addr1594 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1632 (r : Reach c 1632 s) (h : Bound c gx gy) : Site c gx gy 1632 s (cp_async_cg_shared_global ⟨⟨850⟩, 0⟩ ⟨⟨75⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1632 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1603 r (by decide) l,addzero]
    exact addr1603 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1634 (r : Reach c 1634 s) (h : Bound c gx gy) : Site c gx gy 1634 s (cp_async_cg_shared_global ⟨⟨851⟩, 0⟩ ⟨⟨76⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1634 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1604 r (by decide) l,addzero]
    exact addr1604 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1636 (r : Reach c 1636 s) (h : Bound c gx gy) : Site c gx gy 1636 s (cp_async_cg_shared_global ⟨⟨852⟩, 0⟩ ⟨⟨77⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1636 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1605 r (by decide) l,addzero]
    exact addr1605 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1638 (r : Reach c 1638 s) (h : Bound c gx gy) : Site c gx gy 1638 s (cp_async_cg_shared_global ⟨⟨853⟩, 0⟩ ⟨⟨78⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1638 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1606 r (by decide) l,addzero]
    exact addr1606 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1640 (r : Reach c 1640 s) (h : Bound c gx gy) : Site c gx gy 1640 s (cp_async_cg_shared_global ⟨⟨854⟩, 0⟩ ⟨⟨79⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1640 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1607 r (by decide) l,addzero]
    exact addr1607 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1642 (r : Reach c 1642 s) (h : Bound c gx gy) : Site c gx gy 1642 s (cp_async_cg_shared_global ⟨⟨855⟩, 0⟩ ⟨⟨80⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1642 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1608 r (by decide) l,addzero]
    exact addr1608 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1644 (r : Reach c 1644 s) (h : Bound c gx gy) : Site c gx gy 1644 s (cp_async_cg_shared_global ⟨⟨856⟩, 0⟩ ⟨⟨81⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1644 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1609 r (by decide) l,addzero]
    exact addr1609 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem site1646 (r : Reach c 1646 s) (h : Bound c gx gy) : Site c gx gy 1646 s (cp_async_cg_shared_global ⟨⟨857⟩, 0⟩ ⟨⟨82⟩, 0⟩ (.reg ⟨842⟩)) := by
  refine cp_site r h (by decide) (by decide +kernel) (by decide) _ _ _ k1646 (by decide +kernel) 2 (by decide) ?_ ?_
  · intro l; simp only [Addr.read,r1610 r (by decide) l,addzero]
    exact addr1610 h _ (tl _ _) (cnt s).toNat
  · exact size1614 r (by decide)
theorem k1744 : flashAttention[1744]? = some (st_shared_v4_b32 ⟨⟨75⟩, 65536⟩ #v[⟨1330⟩, ⟨1329⟩, ⟨1328⟩, ⟨1327⟩]) := rfl
theorem site1744 (r : Reach c 1744 s) (h : Bound c gx gy) : Site c gx gy 1744 s (st_shared_v4_b32 ⟨⟨75⟩, 65536⟩ #v[⟨1330⟩, ⟨1329⟩, ⟨1328⟩, ⟨1327⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r554 r (by decide) l]
      exact fits1744 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1749 : flashAttention[1749]? = some (st_shared_v4_b32 ⟨⟨75⟩, 66048⟩ #v[⟨1334⟩, ⟨1333⟩, ⟨1332⟩, ⟨1331⟩]) := rfl
theorem site1749 (r : Reach c 1749 s) (h : Bound c gx gy) : Site c gx gy 1749 s (st_shared_v4_b32 ⟨⟨75⟩, 66048⟩ #v[⟨1334⟩, ⟨1333⟩, ⟨1332⟩, ⟨1331⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r554 r (by decide) l]
      exact fits1749 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1754 : flashAttention[1754]? = some (st_shared_v4_b32 ⟨⟨76⟩, 65536⟩ #v[⟨1338⟩, ⟨1337⟩, ⟨1336⟩, ⟨1335⟩]) := rfl
theorem site1754 (r : Reach c 1754 s) (h : Bound c gx gy) : Site c gx gy 1754 s (st_shared_v4_b32 ⟨⟨76⟩, 65536⟩ #v[⟨1338⟩, ⟨1337⟩, ⟨1336⟩, ⟨1335⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r556 r (by decide) l]
      exact fits1754 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1759 : flashAttention[1759]? = some (st_shared_v4_b32 ⟨⟨76⟩, 66048⟩ #v[⟨1342⟩, ⟨1341⟩, ⟨1340⟩, ⟨1339⟩]) := rfl
theorem site1759 (r : Reach c 1759 s) (h : Bound c gx gy) : Site c gx gy 1759 s (st_shared_v4_b32 ⟨⟨76⟩, 66048⟩ #v[⟨1342⟩, ⟨1341⟩, ⟨1340⟩, ⟨1339⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r556 r (by decide) l]
      exact fits1759 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1761 : flashAttention[1761]? = some (ld_shared_v4_b32 #v[⟨1214⟩, ⟨1218⟩, ⟨1222⟩, ⟨1226⟩] ⟨⟨77⟩, 65536⟩) := rfl
theorem site1761 (r : Reach c 1761 s) (h : Bound c gx gy) : Site c gx gy 1761 s (ld_shared_v4_b32 #v[⟨1214⟩, ⟨1218⟩, ⟨1222⟩, ⟨1226⟩] ⟨⟨77⟩, 65536⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r564 r (by decide) l]
      exact fits1761 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1762 : flashAttention[1762]? = some (ld_shared_v4_b32 #v[⟨1215⟩, ⟨1219⟩, ⟨1223⟩, ⟨1227⟩] ⟨⟨78⟩, 67584⟩) := rfl
theorem site1762 (r : Reach c 1762 s) (h : Bound c gx gy) : Site c gx gy 1762 s (ld_shared_v4_b32 #v[⟨1215⟩, ⟨1219⟩, ⟨1223⟩, ⟨1227⟩] ⟨⟨78⟩, 67584⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r566 r (by decide) l]
      exact fits1762 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1763 : flashAttention[1763]? = some (ld_shared_v4_b32 #v[⟨1216⟩, ⟨1220⟩, ⟨1224⟩, ⟨1228⟩] ⟨⟨79⟩, 69632⟩) := rfl
theorem site1763 (r : Reach c 1763 s) (h : Bound c gx gy) : Site c gx gy 1763 s (ld_shared_v4_b32 #v[⟨1216⟩, ⟨1220⟩, ⟨1224⟩, ⟨1228⟩] ⟨⟨79⟩, 69632⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r568 r (by decide) l]
      exact fits1763 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1764 : flashAttention[1764]? = some (ld_shared_v4_b32 #v[⟨1217⟩, ⟨1221⟩, ⟨1225⟩, ⟨1229⟩] ⟨⟨80⟩, 71680⟩) := rfl
theorem site1764 (r : Reach c 1764 s) (h : Bound c gx gy) : Site c gx gy 1764 s (ld_shared_v4_b32 #v[⟨1217⟩, ⟨1221⟩, ⟨1225⟩, ⟨1229⟩] ⟨⟨80⟩, 71680⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r570 r (by decide) l]
      exact fits1764 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1770 : flashAttention[1770]? = some (st_shared_v4_b32 ⟨⟨75⟩, 65536⟩ #v[⟨1346⟩, ⟨1345⟩, ⟨1344⟩, ⟨1343⟩]) := rfl
theorem site1770 (r : Reach c 1770 s) (h : Bound c gx gy) : Site c gx gy 1770 s (st_shared_v4_b32 ⟨⟨75⟩, 65536⟩ #v[⟨1346⟩, ⟨1345⟩, ⟨1344⟩, ⟨1343⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r554 r (by decide) l]
      exact fits1770 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1775 : flashAttention[1775]? = some (st_shared_v4_b32 ⟨⟨75⟩, 66048⟩ #v[⟨1350⟩, ⟨1349⟩, ⟨1348⟩, ⟨1347⟩]) := rfl
theorem site1775 (r : Reach c 1775 s) (h : Bound c gx gy) : Site c gx gy 1775 s (st_shared_v4_b32 ⟨⟨75⟩, 66048⟩ #v[⟨1350⟩, ⟨1349⟩, ⟨1348⟩, ⟨1347⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r554 r (by decide) l]
      exact fits1775 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1780 : flashAttention[1780]? = some (st_shared_v4_b32 ⟨⟨76⟩, 65536⟩ #v[⟨1354⟩, ⟨1353⟩, ⟨1352⟩, ⟨1351⟩]) := rfl
theorem site1780 (r : Reach c 1780 s) (h : Bound c gx gy) : Site c gx gy 1780 s (st_shared_v4_b32 ⟨⟨76⟩, 65536⟩ #v[⟨1354⟩, ⟨1353⟩, ⟨1352⟩, ⟨1351⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r556 r (by decide) l]
      exact fits1780 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1785 : flashAttention[1785]? = some (st_shared_v4_b32 ⟨⟨76⟩, 66048⟩ #v[⟨1358⟩, ⟨1357⟩, ⟨1356⟩, ⟨1355⟩]) := rfl
theorem site1785 (r : Reach c 1785 s) (h : Bound c gx gy) : Site c gx gy 1785 s (st_shared_v4_b32 ⟨⟨76⟩, 66048⟩ #v[⟨1358⟩, ⟨1357⟩, ⟨1356⟩, ⟨1355⟩]) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r556 r (by decide) l]
      exact fits1785 c _ (cnt s).toNat (tl _ _)
    · intro h;exact absurd h (by decide +kernel)
theorem k1787 : flashAttention[1787]? = some (ld_shared_v4_b32 #v[⟨1230⟩, ⟨1234⟩, ⟨1238⟩, ⟨1242⟩] ⟨⟨77⟩, 65536⟩) := rfl
theorem site1787 (r : Reach c 1787 s) (h : Bound c gx gy) : Site c gx gy 1787 s (ld_shared_v4_b32 #v[⟨1230⟩, ⟨1234⟩, ⟨1238⟩, ⟨1242⟩] ⟨⟨77⟩, 65536⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r564 r (by decide) l]
      exact fits1787 c _ (cnt s).toNat (tl _ _)
    · intro _;simp only [Addr.read,r564 r (by decide) l]
      exact (show ∀ t : Fin 128, 65536 ≤ (u564 p0 0 0 0 t.val 0 + 65536).toNat by decide +kernel) ⟨_,tl c.w l⟩
theorem k1788 : flashAttention[1788]? = some (ld_shared_v4_b32 #v[⟨1231⟩, ⟨1235⟩, ⟨1239⟩, ⟨1243⟩] ⟨⟨78⟩, 67584⟩) := rfl
theorem site1788 (r : Reach c 1788 s) (h : Bound c gx gy) : Site c gx gy 1788 s (ld_shared_v4_b32 #v[⟨1231⟩, ⟨1235⟩, ⟨1239⟩, ⟨1243⟩] ⟨⟨78⟩, 67584⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r566 r (by decide) l]
      exact fits1788 c _ (cnt s).toNat (tl _ _)
    · intro _;simp only [Addr.read,r566 r (by decide) l]
      exact (show ∀ t : Fin 128, 65536 ≤ (u566 p0 0 0 0 t.val 0 + 67584).toNat by decide +kernel) ⟨_,tl c.w l⟩
theorem k1789 : flashAttention[1789]? = some (ld_shared_v4_b32 #v[⟨1232⟩, ⟨1236⟩, ⟨1240⟩, ⟨1244⟩] ⟨⟨79⟩, 69632⟩) := rfl
theorem site1789 (r : Reach c 1789 s) (h : Bound c gx gy) : Site c gx gy 1789 s (ld_shared_v4_b32 #v[⟨1232⟩, ⟨1236⟩, ⟨1240⟩, ⟨1244⟩] ⟨⟨79⟩, 69632⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r568 r (by decide) l]
      exact fits1789 c _ (cnt s).toNat (tl _ _)
    · intro _;simp only [Addr.read,r568 r (by decide) l]
      exact (show ∀ t : Fin 128, 65536 ≤ (u568 p0 0 0 0 t.val 0 + 69632).toNat by decide +kernel) ⟨_,tl c.w l⟩
theorem k1790 : flashAttention[1790]? = some (ld_shared_v4_b32 #v[⟨1233⟩, ⟨1237⟩, ⟨1241⟩, ⟨1245⟩] ⟨⟨80⟩, 71680⟩) := rfl
theorem site1790 (r : Reach c 1790 s) (h : Bound c gx gy) : Site c gx gy 1790 s (ld_shared_v4_b32 #v[⟨1233⟩, ⟨1237⟩, ⟨1241⟩, ⟨1245⟩] ⟨⟨80⟩, 71680⟩) := by
  refine shared_site r (by decide) _ (fun _ => trivial) (by decide +kernel) ?_ (by intro h;cases h)
  · intro l x hx
    simp only [Instr.accesses,List.mem_singleton] at hx; subst x
    refine ⟨_,16,rfl,rfl,(by intro hh;cases hh),?_,?_⟩
    · simp only [Addr.read,r570 r (by decide) l]
      exact fits1790 c _ (cnt s).toNat (tl _ _)
    · intro _;simp only [Addr.read,r570 r (by decide) l]
      exact (show ∀ t : Fin 128, 65536 ≤ (u570 p0 0 0 0 t.val 0 + 71680).toNat by decide +kernel) ⟨_,tl c.w l⟩
theorem k1791 : flashAttention[1791]? = some (st_global_v4_b32 ⟨⟨83⟩, 0⟩ #v[⟨1214⟩, ⟨1215⟩, ⟨1216⟩, ⟨1217⟩]) := rfl
theorem site1791 (r : Reach c 1791 s) (h : Bound c gx gy) : Site c gx gy 1791 s (st_global_v4_b32 ⟨⟨83⟩, 0⟩ #v[⟨1214⟩, ⟨1215⟩, ⟨1216⟩, ⟨1217⟩]) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 3 16 (by decide) ?_ rfl (by decide) rfl (by change true = true ↔ 3 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r1731 r (by decide) l,addzero]
  exact addr1731 h _ (tl _ _) (zactive r h (by decide))
theorem k1792 : flashAttention[1792]? = some (st_global_v4_b32 ⟨⟨84⟩, 0⟩ #v[⟨1218⟩, ⟨1219⟩, ⟨1220⟩, ⟨1221⟩]) := rfl
theorem site1792 (r : Reach c 1792 s) (h : Bound c gx gy) : Site c gx gy 1792 s (st_global_v4_b32 ⟨⟨84⟩, 0⟩ #v[⟨1218⟩, ⟨1219⟩, ⟨1220⟩, ⟨1221⟩]) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 3 16 (by decide) ?_ rfl (by decide) rfl (by change true = true ↔ 3 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r1732 r (by decide) l,addzero]
  exact addr1732 h _ (tl _ _) (zactive r h (by decide))
theorem k1793 : flashAttention[1793]? = some (st_global_v4_b32 ⟨⟨85⟩, 0⟩ #v[⟨1222⟩, ⟨1223⟩, ⟨1224⟩, ⟨1225⟩]) := rfl
theorem site1793 (r : Reach c 1793 s) (h : Bound c gx gy) : Site c gx gy 1793 s (st_global_v4_b32 ⟨⟨85⟩, 0⟩ #v[⟨1222⟩, ⟨1223⟩, ⟨1224⟩, ⟨1225⟩]) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 3 16 (by decide) ?_ rfl (by decide) rfl (by change true = true ↔ 3 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r1733 r (by decide) l,addzero]
  exact addr1733 h _ (tl _ _) (zactive r h (by decide))
theorem k1794 : flashAttention[1794]? = some (st_global_v4_b32 ⟨⟨86⟩, 0⟩ #v[⟨1226⟩, ⟨1227⟩, ⟨1228⟩, ⟨1229⟩]) := rfl
theorem site1794 (r : Reach c 1794 s) (h : Bound c gx gy) : Site c gx gy 1794 s (st_global_v4_b32 ⟨⟨86⟩, 0⟩ #v[⟨1226⟩, ⟨1227⟩, ⟨1228⟩, ⟨1229⟩]) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 3 16 (by decide) ?_ rfl (by decide) rfl (by change true = true ↔ 3 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r1734 r (by decide) l,addzero]
  exact addr1734 h _ (tl _ _) (zactive r h (by decide))
theorem k1795 : flashAttention[1795]? = some (st_global_v4_b32 ⟨⟨87⟩, 0⟩ #v[⟨1230⟩, ⟨1231⟩, ⟨1232⟩, ⟨1233⟩]) := rfl
theorem site1795 (r : Reach c 1795 s) (h : Bound c gx gy) : Site c gx gy 1795 s (st_global_v4_b32 ⟨⟨87⟩, 0⟩ #v[⟨1230⟩, ⟨1231⟩, ⟨1232⟩, ⟨1233⟩]) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 3 16 (by decide) ?_ rfl (by decide) rfl (by change true = true ↔ 3 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r1735 r (by decide) l,addzero]
  exact addr1735 h _ (tl _ _) (zactive r h (by decide))
theorem k1796 : flashAttention[1796]? = some (st_global_v4_b32 ⟨⟨88⟩, 0⟩ #v[⟨1234⟩, ⟨1235⟩, ⟨1236⟩, ⟨1237⟩]) := rfl
theorem site1796 (r : Reach c 1796 s) (h : Bound c gx gy) : Site c gx gy 1796 s (st_global_v4_b32 ⟨⟨88⟩, 0⟩ #v[⟨1234⟩, ⟨1235⟩, ⟨1236⟩, ⟨1237⟩]) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 3 16 (by decide) ?_ rfl (by decide) rfl (by change true = true ↔ 3 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r1736 r (by decide) l,addzero]
  exact addr1736 h _ (tl _ _) (zactive r h (by decide))
theorem k1797 : flashAttention[1797]? = some (st_global_v4_b32 ⟨⟨89⟩, 0⟩ #v[⟨1238⟩, ⟨1239⟩, ⟨1240⟩, ⟨1241⟩]) := rfl
theorem site1797 (r : Reach c 1797 s) (h : Bound c gx gy) : Site c gx gy 1797 s (st_global_v4_b32 ⟨⟨89⟩, 0⟩ #v[⟨1238⟩, ⟨1239⟩, ⟨1240⟩, ⟨1241⟩]) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 3 16 (by decide) ?_ rfl (by decide) rfl (by change true = true ↔ 3 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r1737 r (by decide) l,addzero]
  exact addr1737 h _ (tl _ _) (zactive r h (by decide))
theorem k1798 : flashAttention[1798]? = some (st_global_v4_b32 ⟨⟨90⟩, 0⟩ #v[⟨1242⟩, ⟨1243⟩, ⟨1244⟩, ⟨1245⟩]) := rfl
theorem site1798 (r : Reach c 1798 s) (h : Bound c gx gy) : Site c gx gy 1798 s (st_global_v4_b32 ⟨⟨90⟩, 0⟩ #v[⟨1242⟩, ⟨1243⟩, ⟨1244⟩, ⟨1245⟩]) := by
  refine g_alone (by decide) (fun _ => trivial) ?_
  intro l x hx
  simp only [Instr.accesses,List.mem_singleton] at hx;subst x
  refine global_ok h l _ _ 3 16 (by decide) ?_ rfl (by decide) rfl (by change true = true ↔ 3 = 3;decide) (by intros;first | contradiction | rfl)
  simp only [Addr.read,r1738 r (by decide) l,addzero]
  exact addr1738 h _ (tl _ _) (zactive r h (by decide))

end FA
--- AGENT
