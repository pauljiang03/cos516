import Agent.Moe2.Helper.RaceMask
import Agent.Moe2.Helper.RaceAddress

namespace M
open RaceLib
variable {e : Nat}

theorem cp_q24 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q24 (tv t) (BitVec.ofNat 32 p) P) (V.r61 (tv t) (BitVec.ofNat 32 p) P) :=
  src_q24 P h l p hp t ha _ (mask_q24 P h l p hp t ha)

theorem cp_q25 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q25 (tv t) (BitVec.ofNat 32 p) P) (V.r63 (tv t) (BitVec.ofNat 32 p) P) :=
  src_q25 P h l p hp t ha _ (mask_q25 P h l p hp t ha)

theorem cp_q26 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q26 (tv t) (BitVec.ofNat 32 p) P) (V.r66 (tv t) P) :=
  src_q26 P h l p hp t ha _ (mask_q26 P h l p hp t ha)

theorem cp_q27 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q27 (tv t) (BitVec.ofNat 32 p) P) (V.r66 (tv t) P) :=
  src_q27 P h l p hp t ha _ (mask_q27 P h l p hp t ha)

theorem cp_q28 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q28 (tv t) (BitVec.ofNat 32 p) P) (V.r68 (tv t) (BitVec.ofNat 32 p) P) :=
  src_q28 P h l p hp t ha _ (mask_q28 P h l p hp t ha)

theorem cp_q29 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q29 (tv t) (BitVec.ofNat 32 p) P) (V.r70 (tv t) (BitVec.ofNat 32 p) P) :=
  src_q29 P h l p hp t ha _ (mask_q29 P h l p hp t ha)

theorem cp_q30 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q30 (tv t) (BitVec.ofNat 32 p) P) (V.r73 (tv t) P) :=
  src_q30 P h l p hp t ha _ (mask_q30 P h l p hp t ha)

theorem cp_q31 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) :
    SrcOK e P (V.q31 (tv t) (BitVec.ofNat 32 p) P) (V.r73 (tv t) P) :=
  src_q31 P h l p hp t ha _ (mask_q31 P h l p hp t ha)

theorem cp_c62 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    SrcOK e P (c62 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr146 (tv t) (BitVec.ofNat 32 p) P (c296 P j) (c333 j)) :=
  src_c62 P h l p hp t ha j _ (mask_c62 P h l p hp t ha j hj)

theorem cp_c63 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    SrcOK e P (c63 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr148 (tv t) (BitVec.ofNat 32 p) P (c296 P j) (c333 j)) :=
  src_c63 P h l p hp t ha j _ (mask_c63 P h l p hp t ha j hj)

theorem cp_c64 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    SrcOK e P (c64 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr151 (tv t) P (c296 P j) (c333 j)) :=
  src_c64 P h l p hp t ha j _ (mask_c64 P h l p hp t ha j hj)

theorem cp_c65 (P : Inputs) (h : PR e P) (l : LV e P) (p : Nat) (hp : p < gm P * gn P) (t : Fin 128) (ha : active P p) (j : Nat) (hj : j < nit P) :
    SrcOK e P (c65 (tv t) (BitVec.ofNat 32 p) P j) (V.Lr151 (tv t) P (c296 P j) (c333 j)) :=
  src_c65 P h l p hp t ha j _ (mask_c65 P h l p hp t ha j hj)
end M
