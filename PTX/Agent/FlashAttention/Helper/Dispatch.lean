import Agent.FlashAttention.Helper.Sites3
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
def noAcc (i : Instr) : Bool :=
  match i with
  | ld_shared_v4_b32 _ _ | st_shared_v4_b32 _ _ | st_global_v4_b32 _ _
  | ldmatrix_sync_aligned_m8n8_x4_shared_b16 _ _ | ldmatrix_sync_aligned_m8n8_x4_trans_shared_b16 _ _
  | atom_global_gpu_acq_rel_add_noftz_f16x2 _ _ _ | ld_global_b16 _ _ | ld_global_b32 _ _
  | ld_global_v4_b32 _ _ | ld_shared_v2_b32 _ _ | st_shared_b32 _ _ | st_shared_v2_b32 _ _
  | st_shared_v4_b16 _ _ | cp_async_cg_shared_global _ _ _ | cp_async_wait_group _ | div_s32 _ _ _ | rem_s32 _ _ _ => false
  | _ => true


theorem easySite (i : Instr) (h : noAcc i = true) : Site c gx gy a s i := by
  have he : ∀ l, i.accesses c.ar s l = [] := by
    intro l;cases i <;> first | rfl | simp [noAcc] at h
  have hd : ∀ l, Dyn i s l := by
    intro l;cases i <;> first | exact True.intro | simp [noAcc] at h
  simp [Site, Local, he, hd]

def group0 := [71, 76, 81, 86, 91, 96, 101, 106, 159, 161, 163, 165, 167, 169, 171, 173]
theorem lookup0 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group0.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group0] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k71] at hk;cases hk;exact site71 r h
  · rw [k76] at hk;cases hk;exact site76 r h
  · rw [k81] at hk;cases hk;exact site81 r h
  · rw [k86] at hk;cases hk;exact site86 r h
  · rw [k91] at hk;cases hk;exact site91 r h
  · rw [k96] at hk;cases hk;exact site96 r h
  · rw [k101] at hk;cases hk;exact site101 r h
  · rw [k106] at hk;cases hk;exact site106 r h
  · rw [k159] at hk;cases hk;exact site159 r h
  · rw [k161] at hk;cases hk;exact site161 r h
  · rw [k163] at hk;cases hk;exact site163 r h
  · rw [k165] at hk;cases hk;exact site165 r h
  · rw [k167] at hk;cases hk;exact site167 r h
  · rw [k169] at hk;cases hk;exact site169 r h
  · rw [k171] at hk;cases hk;exact site171 r h
  · rw [k173] at hk;cases hk;exact site173 r h
def group1 := [176, 178, 180, 182, 184, 186, 188, 190, 237, 239, 241, 243, 245, 247, 249, 251]
theorem lookup1 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group1.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group1] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k176] at hk;cases hk;exact site176 r h
  · rw [k178] at hk;cases hk;exact site178 r h
  · rw [k180] at hk;cases hk;exact site180 r h
  · rw [k182] at hk;cases hk;exact site182 r h
  · rw [k184] at hk;cases hk;exact site184 r h
  · rw [k186] at hk;cases hk;exact site186 r h
  · rw [k188] at hk;cases hk;exact site188 r h
  · rw [k190] at hk;cases hk;exact site190 r h
  · rw [k237] at hk;cases hk;exact site237 r h
  · rw [k239] at hk;cases hk;exact site239 r h
  · rw [k241] at hk;cases hk;exact site241 r h
  · rw [k243] at hk;cases hk;exact site243 r h
  · rw [k245] at hk;cases hk;exact site245 r h
  · rw [k247] at hk;cases hk;exact site247 r h
  · rw [k249] at hk;cases hk;exact site249 r h
  · rw [k251] at hk;cases hk;exact site251 r h
def group2 := [254, 256, 258, 260, 262, 264, 266, 268, 674, 704, 713, 722, 731, 740, 749, 758]
theorem lookup2 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group2.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group2] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k254] at hk;cases hk;exact site254 r h
  · rw [k256] at hk;cases hk;exact site256 r h
  · rw [k258] at hk;cases hk;exact site258 r h
  · rw [k260] at hk;cases hk;exact site260 r h
  · rw [k262] at hk;cases hk;exact site262 r h
  · rw [k264] at hk;cases hk;exact site264 r h
  · rw [k266] at hk;cases hk;exact site266 r h
  · rw [k268] at hk;cases hk;exact site268 r h
  · rw [k674] at hk;cases hk;exact site674 r h
  · rw [k704] at hk;cases hk;exact site704 r h
  · rw [k713] at hk;cases hk;exact site713 r h
  · rw [k722] at hk;cases hk;exact site722 r h
  · rw [k731] at hk;cases hk;exact site731 r h
  · rw [k740] at hk;cases hk;exact site740 r h
  · rw [k749] at hk;cases hk;exact site749 r h
  · rw [k758] at hk;cases hk;exact site758 r h
def group3 := [767, 905, 910, 911, 912, 913, 915, 916, 917, 918, 923, 928, 933, 938, 943, 948]
theorem lookup3 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group3.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group3] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k767] at hk;cases hk;exact site767 r h
  · rw [k905] at hk;cases hk;exact site905 r h
  · rw [k910] at hk;cases hk;exact site910 r h
  · rw [k911] at hk;cases hk;exact site911 r h
  · rw [k912] at hk;cases hk;exact site912 r h
  · rw [k913] at hk;cases hk;exact site913 r h
  · rw [k915] at hk;cases hk;exact site915 r h
  · rw [k916] at hk;cases hk;exact site916 r h
  · rw [k917] at hk;cases hk;exact site917 r h
  · rw [k918] at hk;cases hk;exact site918 r h
  · rw [k923] at hk;cases hk;exact site923 r h
  · rw [k928] at hk;cases hk;exact site928 r h
  · rw [k933] at hk;cases hk;exact site933 r h
  · rw [k938] at hk;cases hk;exact site938 r h
  · rw [k943] at hk;cases hk;exact site943 r h
  · rw [k948] at hk;cases hk;exact site948 r h
def group4 := [953, 958, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973]
theorem lookup4 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group4.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group4] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k953] at hk;cases hk;exact site953 r h
  · rw [k958] at hk;cases hk;exact site958 r h
  · rw [k960] at hk;cases hk;exact site960 r h
  · rw [k961] at hk;cases hk;exact site961 r h
  · rw [k962] at hk;cases hk;exact site962 r h
  · rw [k963] at hk;cases hk;exact site963 r h
  · rw [k964] at hk;cases hk;exact site964 r h
  · rw [k965] at hk;cases hk;exact site965 r h
  · rw [k966] at hk;cases hk;exact site966 r h
  · rw [k967] at hk;cases hk;exact site967 r h
  · rw [k968] at hk;cases hk;exact site968 r h
  · rw [k969] at hk;cases hk;exact site969 r h
  · rw [k970] at hk;cases hk;exact site970 r h
  · rw [k971] at hk;cases hk;exact site971 r h
  · rw [k972] at hk;cases hk;exact site972 r h
  · rw [k973] at hk;cases hk;exact site973 r h
def group5 := [974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989]
theorem lookup5 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group5.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group5] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k974] at hk;cases hk;exact site974 r h
  · rw [k975] at hk;cases hk;exact site975 r h
  · rw [k976] at hk;cases hk;exact site976 r h
  · rw [k977] at hk;cases hk;exact site977 r h
  · rw [k978] at hk;cases hk;exact site978 r h
  · rw [k979] at hk;cases hk;exact site979 r h
  · rw [k980] at hk;cases hk;exact site980 r h
  · rw [k981] at hk;cases hk;exact site981 r h
  · rw [k982] at hk;cases hk;exact site982 r h
  · rw [k983] at hk;cases hk;exact site983 r h
  · rw [k984] at hk;cases hk;exact site984 r h
  · rw [k985] at hk;cases hk;exact site985 r h
  · rw [k986] at hk;cases hk;exact site986 r h
  · rw [k987] at hk;cases hk;exact site987 r h
  · rw [k988] at hk;cases hk;exact site988 r h
  · rw [k989] at hk;cases hk;exact site989 r h
def group6 := [990, 991, 1145, 1147, 1149, 1151, 1338, 1340, 1342, 1344, 1346, 1348, 1350, 1352, 1354, 1356]
theorem lookup6 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group6.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group6] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k990] at hk;cases hk;exact site990 r h
  · rw [k991] at hk;cases hk;exact site991 r h
  · rw [k1145] at hk;cases hk;exact site1145 r h
  · rw [k1147] at hk;cases hk;exact site1147 r h
  · rw [k1149] at hk;cases hk;exact site1149 r h
  · rw [k1151] at hk;cases hk;exact site1151 r h
  · rw [k1338] at hk;cases hk;exact site1338 r h
  · rw [k1340] at hk;cases hk;exact site1340 r h
  · rw [k1342] at hk;cases hk;exact site1342 r h
  · rw [k1344] at hk;cases hk;exact site1344 r h
  · rw [k1346] at hk;cases hk;exact site1346 r h
  · rw [k1348] at hk;cases hk;exact site1348 r h
  · rw [k1350] at hk;cases hk;exact site1350 r h
  · rw [k1352] at hk;cases hk;exact site1352 r h
  · rw [k1354] at hk;cases hk;exact site1354 r h
  · rw [k1356] at hk;cases hk;exact site1356 r h
def group7 := [1358, 1360, 1362, 1364, 1366, 1368, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379]
theorem lookup7 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group7.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group7] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k1358] at hk;cases hk;exact site1358 r h
  · rw [k1360] at hk;cases hk;exact site1360 r h
  · rw [k1362] at hk;cases hk;exact site1362 r h
  · rw [k1364] at hk;cases hk;exact site1364 r h
  · rw [k1366] at hk;cases hk;exact site1366 r h
  · rw [k1368] at hk;cases hk;exact site1368 r h
  · rw [k1370] at hk;cases hk;exact site1370 r h
  · rw [k1371] at hk;cases hk;exact site1371 r h
  · rw [k1372] at hk;cases hk;exact site1372 r h
  · rw [k1373] at hk;cases hk;exact site1373 r h
  · rw [k1374] at hk;cases hk;exact site1374 r h
  · rw [k1375] at hk;cases hk;exact site1375 r h
  · rw [k1376] at hk;cases hk;exact site1376 r h
  · rw [k1377] at hk;cases hk;exact site1377 r h
  · rw [k1378] at hk;cases hk;exact site1378 r h
  · rw [k1379] at hk;cases hk;exact site1379 r h
def group8 := [1380, 1381, 1382, 1383, 1384, 1385, 1387, 1388, 1389, 1390, 1392, 1393, 1394, 1395, 1517, 1519]
theorem lookup8 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group8.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group8] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k1380] at hk;cases hk;exact site1380 r h
  · rw [k1381] at hk;cases hk;exact site1381 r h
  · rw [k1382] at hk;cases hk;exact site1382 r h
  · rw [k1383] at hk;cases hk;exact site1383 r h
  · rw [k1384] at hk;cases hk;exact site1384 r h
  · rw [k1385] at hk;cases hk;exact site1385 r h
  · rw [k1387] at hk;cases hk;exact site1387 r h
  · rw [k1388] at hk;cases hk;exact site1388 r h
  · rw [k1389] at hk;cases hk;exact site1389 r h
  · rw [k1390] at hk;cases hk;exact site1390 r h
  · rw [k1392] at hk;cases hk;exact site1392 r h
  · rw [k1393] at hk;cases hk;exact site1393 r h
  · rw [k1394] at hk;cases hk;exact site1394 r h
  · rw [k1395] at hk;cases hk;exact site1395 r h
  · rw [k1517] at hk;cases hk;exact site1517 r h
  · rw [k1519] at hk;cases hk;exact site1519 r h
def group9 := [1521, 1523, 1615, 1617, 1619, 1621, 1623, 1625, 1627, 1629, 1632, 1634, 1636, 1638, 1640, 1642]
theorem lookup9 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group9.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group9] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k1521] at hk;cases hk;exact site1521 r h
  · rw [k1523] at hk;cases hk;exact site1523 r h
  · rw [k1615] at hk;cases hk;exact site1615 r h
  · rw [k1617] at hk;cases hk;exact site1617 r h
  · rw [k1619] at hk;cases hk;exact site1619 r h
  · rw [k1621] at hk;cases hk;exact site1621 r h
  · rw [k1623] at hk;cases hk;exact site1623 r h
  · rw [k1625] at hk;cases hk;exact site1625 r h
  · rw [k1627] at hk;cases hk;exact site1627 r h
  · rw [k1629] at hk;cases hk;exact site1629 r h
  · rw [k1632] at hk;cases hk;exact site1632 r h
  · rw [k1634] at hk;cases hk;exact site1634 r h
  · rw [k1636] at hk;cases hk;exact site1636 r h
  · rw [k1638] at hk;cases hk;exact site1638 r h
  · rw [k1640] at hk;cases hk;exact site1640 r h
  · rw [k1642] at hk;cases hk;exact site1642 r h
def group10 := [1644, 1646, 1744, 1749, 1754, 1759, 1761, 1762, 1763, 1764, 1770, 1775, 1780, 1785, 1787, 1788]
theorem lookup10 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group10.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group10] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k1644] at hk;cases hk;exact site1644 r h
  · rw [k1646] at hk;cases hk;exact site1646 r h
  · rw [k1744] at hk;cases hk;exact site1744 r h
  · rw [k1749] at hk;cases hk;exact site1749 r h
  · rw [k1754] at hk;cases hk;exact site1754 r h
  · rw [k1759] at hk;cases hk;exact site1759 r h
  · rw [k1761] at hk;cases hk;exact site1761 r h
  · rw [k1762] at hk;cases hk;exact site1762 r h
  · rw [k1763] at hk;cases hk;exact site1763 r h
  · rw [k1764] at hk;cases hk;exact site1764 r h
  · rw [k1770] at hk;cases hk;exact site1770 r h
  · rw [k1775] at hk;cases hk;exact site1775 r h
  · rw [k1780] at hk;cases hk;exact site1780 r h
  · rw [k1785] at hk;cases hk;exact site1785 r h
  · rw [k1787] at hk;cases hk;exact site1787 r h
  · rw [k1788] at hk;cases hk;exact site1788 r h
def group11 := [1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1865]
theorem lookup11 {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) (hx : group11.contains a = true) :
    Site c gx gy a s i.core := by
  simp [group11] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [k1789] at hk;cases hk;exact site1789 r h
  · rw [k1790] at hk;cases hk;exact site1790 r h
  · rw [k1791] at hk;cases hk;exact site1791 r h
  · rw [k1792] at hk;cases hk;exact site1792 r h
  · rw [k1793] at hk;cases hk;exact site1793 r h
  · rw [k1794] at hk;cases hk;exact site1794 r h
  · rw [k1795] at hk;cases hk;exact site1795 r h
  · rw [k1796] at hk;cases hk;exact site1796 r h
  · rw [k1797] at hk;cases hk;exact site1797 r h
  · rw [k1798] at hk;cases hk;exact site1798 r h
  · rw [k1865] at hk;cases hk;exact site1865 r h
def covers (a : Nat) (i : Instr) := noAcc i.core || group0.contains a || group1.contains a || group2.contains a || group3.contains a || group4.contains a || group5.contains a || group6.contains a || group7.contains a || group8.contains a || group9.contains a || group10.contains a || group11.contains a
theorem coversAll : allIdx covers 0 flashAttention = true := by decide +kernel

theorem lookup {i : Instr} (r : Reach c a s) (h : Bound c gx gy)
    (hk : flashAttention[a]? = some i) : Site c gx gy a s i.core := by
  have hh := allIdx_get _ _ coversAll _ _ hk
  simp only [covers,Nat.zero_add,Bool.or_eq_true] at hh
  rcases hh with hh | hh
  case inr => exact lookup11 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup10 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup9 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup8 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup7 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup6 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup5 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup4 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup3 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup2 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup1 r h hk hh
  rcases hh with hh | hh
  case inr => exact lookup0 r h hk hh
  exact easySite _ hh
end FA
--- AGENT
