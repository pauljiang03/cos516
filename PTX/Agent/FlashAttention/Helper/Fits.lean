import Agent.FlashAttention.Helper.Shared
--- AGENT
namespace FA
open Instr TA
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
variable {c : Ctx} {a : Nat} {s : State}
def p0 : Params := ⟨fun _ => 0,fun _ => 0⟩
theorem fits910 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u909 c.p c.x c.y c.z t j + 0).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 1 j.val t.val (u909 p0 0 0 0 t.val j.val + 0).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 1 (j%2) t (u909 p0 0 0 0 t (j%2) + 0).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits911 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u909 c.p c.x c.y c.z t j + 128).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 1 j.val t.val (u909 p0 0 0 0 t.val j.val + 128).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 1 (j%2) t (u909 p0 0 0 0 t (j%2) + 128).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits912 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u909 c.p c.x c.y c.z t j + 8192).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 1 j.val t.val (u909 p0 0 0 0 t.val j.val + 8192).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 1 (j%2) t (u909 p0 0 0 0 t (j%2) + 8192).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits913 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u909 c.p c.x c.y c.z t j + 8320).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 1 j.val t.val (u909 p0 0 0 0 t.val j.val + 8320).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 1 (j%2) t (u909 p0 0 0 0 t (j%2) + 8320).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits915 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u914 c.p c.x c.y c.z t j + 0).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 1 j.val t.val (u914 p0 0 0 0 t.val j.val + 0).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 1 (j%2) t (u914 p0 0 0 0 t (j%2) + 0).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits916 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u914 c.p c.x c.y c.z t j + 128).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 1 j.val t.val (u914 p0 0 0 0 t.val j.val + 128).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 1 (j%2) t (u914 p0 0 0 0 t (j%2) + 128).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits917 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u914 c.p c.x c.y c.z t j + 8192).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 1 j.val t.val (u914 p0 0 0 0 t.val j.val + 8192).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 1 (j%2) t (u914 p0 0 0 0 t (j%2) + 8192).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits918 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u914 c.p c.x c.y c.z t j + 8320).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 1 j.val t.val (u914 p0 0 0 0 t.val j.val + 8320).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 1 (j%2) t (u914 p0 0 0 0 t (j%2) + 8320).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits923 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u157 c.p c.x c.y c.z t 0 + 65536).toNat 16 true := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 1 j.val t.val (u157 p0 0 0 0 t.val 0 + 65536).toNat 16 true by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits928 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u157 c.p c.x c.y c.z t 0 + 67584).toNat 16 true := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 1 j.val t.val (u157 p0 0 0 0 t.val 0 + 67584).toNat 16 true by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits933 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u157 c.p c.x c.y c.z t 0 + 69632).toNat 16 true := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 1 j.val t.val (u157 p0 0 0 0 t.val 0 + 69632).toNat 16 true by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits938 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u157 c.p c.x c.y c.z t 0 + 71680).toNat 16 true := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 1 j.val t.val (u157 p0 0 0 0 t.val 0 + 71680).toNat 16 true by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits943 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u157 c.p c.x c.y c.z t 0 + 73728).toNat 16 true := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 1 j.val t.val (u157 p0 0 0 0 t.val 0 + 73728).toNat 16 true by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits948 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u157 c.p c.x c.y c.z t 0 + 75776).toNat 16 true := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 1 j.val t.val (u157 p0 0 0 0 t.val 0 + 75776).toNat 16 true by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits953 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u157 c.p c.x c.y c.z t 0 + 77824).toNat 16 true := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 1 j.val t.val (u157 p0 0 0 0 t.val 0 + 77824).toNat 16 true by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits958 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 1 (j%2) t (u157 c.p c.x c.y c.z t 0 + 79872).toNat 16 true := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 1 j.val t.val (u157 p0 0 0 0 t.val 0 + 79872).toNat 16 true by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits960 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u456 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u456 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits961 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u457 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u457 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits962 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u458 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u458 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits963 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u459 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u459 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits964 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u460 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u460 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits965 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u461 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u461 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits966 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u462 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u462 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits967 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u463 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u463 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits968 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u466 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u466 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits969 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u467 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u467 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits970 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u468 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u468 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits971 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u469 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u469 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits972 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u470 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u470 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits973 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u471 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u471 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits974 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u472 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u472 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits975 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u473 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u473 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits976 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u476 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u476 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits977 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u477 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u477 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits978 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u478 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u478 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits979 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u479 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u479 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits980 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u480 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u480 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits981 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u481 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u481 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits982 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u482 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u482 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits983 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u483 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u483 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits984 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u486 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u486 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits985 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u487 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u487 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits986 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u488 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u488 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits987 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u489 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u489 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits988 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u490 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u490 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits989 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u491 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u491 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits990 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u492 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u492 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits991 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 2 0 t (u493 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 2 0 t.val (u493 p0 0 0 0 t.val 0 + 0).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1145 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 3 0 t (u500 c.p c.x c.y c.z t 0 + 65536).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 3 0 t.val (u500 p0 0 0 0 t.val 0 + 65536).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1147 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 4 0 t (u503 c.p c.x c.y c.z t 0 + 65536).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 4 0 t.val (u503 p0 0 0 0 t.val 0 + 65536).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1149 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 5 0 t (u500 c.p c.x c.y c.z t 0 + 65536).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 5 0 t.val (u500 p0 0 0 0 t.val 0 + 65536).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1151 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 6 0 t (u503 c.p c.x c.y c.z t 0 + 65536).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 6 0 t.val (u503 p0 0 0 0 t.val 0 + 65536).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1338 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u511 c.p c.x c.y c.z t 0 + 65536).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u511 p0 0 0 0 t.val 0 + 65536).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1340 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u511 c.p c.x c.y c.z t 0 + 66560).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u511 p0 0 0 0 t.val 0 + 66560).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1342 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u511 c.p c.x c.y c.z t 0 + 67584).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u511 p0 0 0 0 t.val 0 + 67584).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1344 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u511 c.p c.x c.y c.z t 0 + 68608).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u511 p0 0 0 0 t.val 0 + 68608).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1346 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u511 c.p c.x c.y c.z t 0 + 69632).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u511 p0 0 0 0 t.val 0 + 69632).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1348 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u511 c.p c.x c.y c.z t 0 + 70656).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u511 p0 0 0 0 t.val 0 + 70656).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1350 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u511 c.p c.x c.y c.z t 0 + 71680).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u511 p0 0 0 0 t.val 0 + 71680).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1352 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u511 c.p c.x c.y c.z t 0 + 72704).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u511 p0 0 0 0 t.val 0 + 72704).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1354 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u513 c.p c.x c.y c.z t 0 + 65536).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u513 p0 0 0 0 t.val 0 + 65536).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1356 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u513 c.p c.x c.y c.z t 0 + 66560).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u513 p0 0 0 0 t.val 0 + 66560).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1358 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u513 c.p c.x c.y c.z t 0 + 67584).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u513 p0 0 0 0 t.val 0 + 67584).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1360 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u513 c.p c.x c.y c.z t 0 + 68608).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u513 p0 0 0 0 t.val 0 + 68608).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1362 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u513 c.p c.x c.y c.z t 0 + 69632).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u513 p0 0 0 0 t.val 0 + 69632).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1364 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u513 c.p c.x c.y c.z t 0 + 70656).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u513 p0 0 0 0 t.val 0 + 70656).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1366 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u513 c.p c.x c.y c.z t 0 + 71680).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u513 p0 0 0 0 t.val 0 + 71680).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1368 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 7 0 t (u513 c.p c.x c.y c.z t 0 + 72704).toNat 4 true := by
  exact (show ∀ t : Fin 128, Fits 7 0 t.val (u513 p0 0 0 0 t.val 0 + 72704).toNat 4 true from by decide +kernel) ⟨t,ht⟩
theorem fits1370 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u518 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u518 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1371 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u519 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u519 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1372 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u520 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u520 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1373 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u521 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u521 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1374 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u524 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u524 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1375 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u525 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u525 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1376 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u526 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u526 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1377 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u527 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u527 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1378 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u530 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u530 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1379 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u531 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u531 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1380 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u532 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u532 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1381 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u533 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u533 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1382 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u536 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u536 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1383 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u537 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u537 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1384 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u538 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u538 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1385 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u539 c.p c.x c.y c.z t 0 + 0).toNat 16 false := by
  exact (show ∀ j : Fin 2, ∀ t : Fin 128, Fits 8 j.val t.val (u539 p0 0 0 0 t.val 0 + 0).toNat 16 false by decide +kernel) ⟨j%2,by omega⟩ ⟨t,ht⟩
theorem fits1387 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u1386 c.p c.x c.y c.z t j + 32768).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 8 j.val t.val (u1386 p0 0 0 0 t.val j.val + 32768).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 8 (j%2) t (u1386 p0 0 0 0 t (j%2) + 32768).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits1388 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u1386 c.p c.x c.y c.z t j + 40960).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 8 j.val t.val (u1386 p0 0 0 0 t.val j.val + 40960).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 8 (j%2) t (u1386 p0 0 0 0 t (j%2) + 40960).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits1389 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u1386 c.p c.x c.y c.z t j + 32896).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 8 j.val t.val (u1386 p0 0 0 0 t.val j.val + 32896).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 8 (j%2) t (u1386 p0 0 0 0 t (j%2) + 32896).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits1390 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u1386 c.p c.x c.y c.z t j + 41088).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 8 j.val t.val (u1386 p0 0 0 0 t.val j.val + 41088).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 8 (j%2) t (u1386 p0 0 0 0 t (j%2) + 41088).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits1392 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u1391 c.p c.x c.y c.z t j + 32768).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 8 j.val t.val (u1391 p0 0 0 0 t.val j.val + 32768).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 8 (j%2) t (u1391 p0 0 0 0 t (j%2) + 32768).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits1393 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u1391 c.p c.x c.y c.z t j + 40960).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 8 j.val t.val (u1391 p0 0 0 0 t.val j.val + 40960).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 8 (j%2) t (u1391 p0 0 0 0 t (j%2) + 40960).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits1394 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u1391 c.p c.x c.y c.z t j + 32896).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 8 j.val t.val (u1391 p0 0 0 0 t.val j.val + 32896).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 8 (j%2) t (u1391 p0 0 0 0 t (j%2) + 32896).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits1395 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 8 (j%2) t (u1391 c.p c.x c.y c.z t j + 41088).toNat 16 false := by
  have hf : ∀ t : Fin 128, ∀ j : Fin 2,
      Fits 8 j.val t.val (u1391 p0 0 0 0 t.val j.val + 41088).toNat 16 false := by decide +kernel
  have he := hf ⟨t,ht⟩ ⟨j%2,by omega⟩
  change Fits 8 (j%2) t (u1391 p0 0 0 0 t (j%2) + 41088).toNat 16 false at he
  simp only [u1386, u1391, u914, u909, u908, u907, u904,Nat.mod_mod] at he ⊢
  exact he
theorem fits1517 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 9 0 t (u500 c.p c.x c.y c.z t 0 + 65536).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 9 0 t.val (u500 p0 0 0 0 t.val 0 + 65536).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1519 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 10 0 t (u503 c.p c.x c.y c.z t 0 + 65536).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 10 0 t.val (u503 p0 0 0 0 t.val 0 + 65536).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1521 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 11 0 t (u500 c.p c.x c.y c.z t 0 + 65536).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 11 0 t.val (u500 p0 0 0 0 t.val 0 + 65536).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1523 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 0 0 t (u503 c.p c.x c.y c.z t 0 + 65536).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 0 0 t.val (u503 p0 0 0 0 t.val 0 + 65536).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1744 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 13 0 t (u554 c.p c.x c.y c.z t 0 + 65536).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 13 0 t.val (u554 p0 0 0 0 t.val 0 + 65536).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1749 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 13 0 t (u554 c.p c.x c.y c.z t 0 + 66048).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 13 0 t.val (u554 p0 0 0 0 t.val 0 + 66048).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1754 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 13 0 t (u556 c.p c.x c.y c.z t 0 + 65536).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 13 0 t.val (u556 p0 0 0 0 t.val 0 + 65536).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1759 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 13 0 t (u556 c.p c.x c.y c.z t 0 + 66048).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 13 0 t.val (u556 p0 0 0 0 t.val 0 + 66048).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1761 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 14 0 t (u564 c.p c.x c.y c.z t 0 + 65536).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 14 0 t.val (u564 p0 0 0 0 t.val 0 + 65536).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1762 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 14 0 t (u566 c.p c.x c.y c.z t 0 + 67584).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 14 0 t.val (u566 p0 0 0 0 t.val 0 + 67584).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1763 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 14 0 t (u568 c.p c.x c.y c.z t 0 + 69632).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 14 0 t.val (u568 p0 0 0 0 t.val 0 + 69632).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1764 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 14 0 t (u570 c.p c.x c.y c.z t 0 + 71680).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 14 0 t.val (u570 p0 0 0 0 t.val 0 + 71680).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1770 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 15 0 t (u554 c.p c.x c.y c.z t 0 + 65536).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 15 0 t.val (u554 p0 0 0 0 t.val 0 + 65536).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1775 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 15 0 t (u554 c.p c.x c.y c.z t 0 + 66048).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 15 0 t.val (u554 p0 0 0 0 t.val 0 + 66048).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1780 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 15 0 t (u556 c.p c.x c.y c.z t 0 + 65536).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 15 0 t.val (u556 p0 0 0 0 t.val 0 + 65536).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1785 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 15 0 t (u556 c.p c.x c.y c.z t 0 + 66048).toNat 16 true := by
  exact (show ∀ t : Fin 128, Fits 15 0 t.val (u556 p0 0 0 0 t.val 0 + 66048).toNat 16 true from by decide +kernel) ⟨t,ht⟩
theorem fits1787 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 0 0 t (u564 c.p c.x c.y c.z t 0 + 65536).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 0 0 t.val (u564 p0 0 0 0 t.val 0 + 65536).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1788 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 0 0 t (u566 c.p c.x c.y c.z t 0 + 67584).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 0 0 t.val (u566 p0 0 0 0 t.val 0 + 67584).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1789 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 0 0 t (u568 c.p c.x c.y c.z t 0 + 69632).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 0 0 t.val (u568 p0 0 0 0 t.val 0 + 69632).toNat 16 false from by decide +kernel) ⟨t,ht⟩
theorem fits1790 (c : Ctx) (t j : Nat) (ht : t < 128) :
    Fits 0 0 t (u570 c.p c.x c.y c.z t 0 + 71680).toNat 16 false := by
  exact (show ∀ t : Fin 128, Fits 0 0 t.val (u570 p0 0 0 0 t.val 0 + 71680).toNat 16 false from by decide +kernel) ⟨t,ht⟩
end FA
--- AGENT
