import Agent.FlashAttention.Helper.Congruence
import Agent.FlashAttention.Helper.Replay
import Agent.FlashAttention.Helper.Link

--- AGENT
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Instr

namespace OPT
open FA.Replay

/-- index of a `mov` that kernel B does not have, the register that it writes, and the index of
the instruction (`ld.global.v4` or `mma`) that writes this register again -/
def wins : List (Nat × Nat × Nat) := [
  (0, 1361, 1868), (0, 1360, 1868), (0, 858, 1868), (0, 1360, 1868), (0, 1185, 1868), (0, 1361, 1868),
  (0, 1212, 1868), (0, 1213, 1868), (0, 223, 1868), (0, 224, 1868), (0, 225, 1868), (0, 226, 1868),
  (0, 227, 1868), (0, 228, 1868), (0, 229, 1868), (0, 410, 1868), (0, 411, 1868), (0, 412, 1868),
  (0, 413, 1868), (0, 414, 1868), (0, 415, 1868), (0, 416, 1868), (0, 1189, 1868), (0, 1190, 1868),
  (0, 1191, 1868), (0, 1192, 1868), (0, 1193, 1868), (0, 1194, 1868), (0, 1195, 1868), (0, 1248, 1868),
  (0, 1249, 1868), (0, 1250, 1868), (0, 1251, 1868), (0, 1252, 1868), (0, 1253, 1868), (0, 1254, 1868),
  (0, 859, 1868),
  (67, 94, 71), (68, 95, 71), (69, 96, 71), (70, 97, 71), (72, 98, 76), (73, 99, 76),
  (74, 100, 76), (75, 101, 76), (77, 102, 81), (78, 103, 81), (79, 104, 81), (80, 105, 81),
  (82, 106, 86), (83, 107, 86), (84, 108, 86), (85, 109, 86), (87, 110, 91), (88, 111, 91),
  (89, 112, 91), (90, 113, 91), (92, 114, 96), (93, 115, 96), (94, 116, 96), (95, 117, 96),
  (97, 118, 101), (98, 119, 101), (99, 120, 101), (100, 121, 101), (102, 122, 106), (103, 123, 106),
  (104, 124, 106), (105, 125, 106), (700, 376, 704), (701, 377, 704), (702, 378, 704), (703, 379, 704),
  (709, 380, 713), (710, 381, 713), (711, 382, 713), (712, 383, 713), (718, 384, 722), (719, 385, 722),
  (720, 386, 722), (721, 387, 722), (727, 388, 731), (728, 389, 731), (729, 390, 731), (730, 391, 731),
  (736, 392, 740), (737, 393, 740), (738, 394, 740), (739, 395, 740), (745, 396, 749), (746, 397, 749),
  (747, 398, 749), (748, 399, 749), (754, 400, 758), (755, 401, 758), (756, 402, 758), (757, 403, 758),
  (763, 404, 767), (764, 405, 767), (765, 406, 767), (766, 407, 767), (993, 509, 997), (994, 510, 997),
  (995, 511, 997), (996, 512, 997), (998, 519, 1002), (999, 520, 1002), (1000, 521, 1002), (1001, 522, 1002),
  (1003, 525, 1007), (1004, 526, 1007), (1005, 527, 1007), (1006, 528, 1007), (1008, 533, 1012), (1009, 534, 1012),
  (1010, 535, 1012), (1011, 536, 1012), (1013, 537, 1017), (1014, 538, 1017), (1015, 539, 1017), (1016, 540, 1017),
  (1018, 545, 1022), (1019, 546, 1022), (1020, 547, 1022), (1021, 548, 1022), (1023, 549, 1027), (1024, 550, 1027),
  (1025, 551, 1027), (1026, 552, 1027), (1028, 558, 1031), (1029, 559, 1031), (1030, 560, 1031)]

/-- the `mov` of `wins` that are copies of a register: index of the `mov`, the register that it
writes, the register that it reads, and the index of the `mma` that reads the copy as `c` and
writes the register again. In kernel B this `mma` reads the source register directly. -/
def cwins : List (Nat × Nat × Nat × Nat) := [
  (907, 1360, 859, 908),
  (993, 509, 557, 997), (994, 510, 557, 997), (995, 511, 557, 997), (996, 512, 557, 997), (998, 519, 557, 1002),
  (999, 520, 557, 1002), (1000, 521, 557, 1002), (1001, 522, 557, 1002), (1003, 525, 557, 1007), (1004, 526, 557, 1007),
  (1005, 527, 557, 1007), (1006, 528, 557, 1007), (1008, 533, 557, 1012), (1009, 534, 557, 1012), (1010, 535, 557, 1012),
  (1011, 536, 557, 1012), (1013, 537, 557, 1017), (1014, 538, 557, 1017), (1015, 539, 557, 1017), (1016, 540, 557, 1017),
  (1018, 545, 557, 1022), (1019, 546, 557, 1022), (1020, 547, 557, 1022), (1021, 548, 557, 1022), (1023, 549, 557, 1027),
  (1024, 550, 557, 1027), (1025, 551, 557, 1027), (1026, 552, 557, 1027), (1028, 558, 557, 1031), (1029, 559, 557, 1031),
  (1030, 560, 557, 1031)]

/-- the copy is in use at instruction `a` -/
def cAct (w : Nat × Nat × Nat × Nat) (a : Nat) : Bool := decide (w.1 < a) && decide (a ≤ w.2.2.2)

/-- no copy is in use at instruction `a` -/
def noC (a : Nat) : Bool := cwins.all fun w => !cAct w a

/-- the window is open at instruction `a`: the register can be different in A and B -/
def actW (w : Nat × Nat × Nat) (a : Nat) : Bool := decide (w.1 < a) && decide (a ≤ w.2.2)

/-- registers that can be different in A and B before instruction `a` -/
def ig (a : Nat) (r : Reg32) : Bool := wins.any fun w => w.2.1 == r.id && actW w a

inductive Kind where
  | gen
  | erase
  | adj (pc : Nat)
  | dead (d : Nat)
  | copy (d s : Nat)
  | ldg
  | cmma (s : Nat)

/-- the kind of each instruction of kernel A (a table; `chk_all` makes sure that it is correct) -/
def kinds : List Kind := [
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .dead 94, .dead 95, .dead 96,
  .dead 97, .ldg, .dead 98, .dead 99, .dead 100, .dead 101, .ldg, .dead 102, .dead 103, .dead 104,
  .dead 105, .ldg, .dead 106, .dead 107, .dead 108, .dead 109, .ldg, .dead 110, .dead 111, .dead 112,
  .dead 113, .ldg, .dead 114, .dead 115, .dead 116, .dead 117, .ldg, .dead 118, .dead 119, .dead 120,
  .dead 121, .ldg, .dead 122, .dead 123, .dead 124, .dead 125, .ldg, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .erase, .erase, .erase, .erase,
  .erase, .erase, .erase, .gen, .adj 204, .adj 205, .adj 206, .adj 207, .adj 208, .adj 209,
  .adj 210, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .adj 220, .adj 221, .adj 222, .adj 223, .adj 224, .adj 225, .adj 226, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .erase, .erase, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .erase, .erase, .erase,
  .erase, .erase, .erase, .erase, .gen, .adj 685, .adj 686, .adj 687, .adj 688, .adj 689,
  .adj 690, .adj 691, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .dead 376, .dead 377, .dead 378, .dead 379, .ldg, .gen, .gen, .gen, .gen, .dead 380,
  .dead 381, .dead 382, .dead 383, .ldg, .gen, .gen, .gen, .gen, .dead 384, .dead 385,
  .dead 386, .dead 387, .ldg, .gen, .gen, .gen, .gen, .dead 388, .dead 389, .dead 390,
  .dead 391, .ldg, .gen, .gen, .gen, .gen, .dead 392, .dead 393, .dead 394, .dead 395,
  .ldg, .gen, .gen, .gen, .gen, .dead 396, .dead 397, .dead 398, .dead 399, .ldg,
  .gen, .gen, .gen, .gen, .dead 400, .dead 401, .dead 402, .dead 403, .ldg, .gen,
  .gen, .gen, .gen, .dead 404, .dead 405, .dead 406, .dead 407, .ldg, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .erase, .erase, .erase, .gen, .gen, .adj 907, .adj 908, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .copy 509 557, .copy 510 557, .copy 511 557, .copy 512 557, .cmma 557, .copy 519 557, .copy 520 557,
  .copy 521 557, .copy 522 557, .cmma 557, .copy 525 557, .copy 526 557, .copy 527 557, .copy 528 557, .cmma 557, .copy 533 557, .copy 534 557,
  .copy 535 557, .copy 536 557, .cmma 557, .copy 537 557, .copy 538 557, .copy 539 557, .copy 540 557, .cmma 557, .copy 545 557, .copy 546 557,
  .copy 547 557, .copy 548 557, .cmma 557, .copy 549 557, .copy 550 557, .copy 551 557, .copy 552 557, .cmma 557, .copy 558 557, .copy 559 557,
  .copy 560 557, .cmma 557, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .erase, .erase, .erase, .gen, .gen, .gen,
  .gen, .gen, .erase, .erase, .erase, .erase, .erase, .erase, .erase, .gen,
  .adj 1580, .adj 1581, .adj 1582, .adj 1583, .adj 1584, .adj 1585, .adj 1586, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .adj 1596, .adj 1597, .adj 1598, .adj 1599,
  .adj 1600, .adj 1601, .adj 1602, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .erase, .erase, .adj 1613, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .erase, .erase, .erase, .erase, .erase, .erase, .erase, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .adj 1724, .adj 1725, .adj 1726, .adj 1727, .adj 1728, .adj 1729,
  .adj 1730, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen,
  .gen, .gen, .gen, .gen, .gen, .gen, .gen, .gen]

def replacement : Nat → Instr
  | 204 => mad_lo_s32 ⟨231⟩ (.reg ⟨91⟩) 8 (.reg ⟨230⟩)
  | 205 => mad_lo_s32 ⟨232⟩ (.reg ⟨91⟩) 16 (.reg ⟨230⟩)
  | 206 => mad_lo_s32 ⟨233⟩ (.reg ⟨91⟩) 24 (.reg ⟨230⟩)
  | 207 => mad_lo_s32 ⟨234⟩ (.reg ⟨91⟩) 32 (.reg ⟨230⟩)
  | 208 => mad_lo_s32 ⟨235⟩ (.reg ⟨91⟩) 40 (.reg ⟨230⟩)
  | 209 => mad_lo_s32 ⟨236⟩ (.reg ⟨91⟩) 48 (.reg ⟨230⟩)
  | 210 => mad_lo_s32 ⟨237⟩ (.reg ⟨91⟩) 56 (.reg ⟨230⟩)
  | 220 => mad_lo_s32 ⟨239⟩ (.reg ⟨92⟩) 8 (.reg ⟨238⟩)
  | 221 => mad_lo_s32 ⟨240⟩ (.reg ⟨92⟩) 16 (.reg ⟨238⟩)
  | 222 => mad_lo_s32 ⟨241⟩ (.reg ⟨92⟩) 24 (.reg ⟨238⟩)
  | 223 => mad_lo_s32 ⟨242⟩ (.reg ⟨92⟩) 32 (.reg ⟨238⟩)
  | 224 => mad_lo_s32 ⟨243⟩ (.reg ⟨92⟩) 40 (.reg ⟨238⟩)
  | 225 => mad_lo_s32 ⟨244⟩ (.reg ⟨92⟩) 48 (.reg ⟨238⟩)
  | 226 => mad_lo_s32 ⟨245⟩ (.reg ⟨92⟩) 56 (.reg ⟨238⟩)
  | 685 => mad_lo_s32 ⟨418⟩ (.reg ⟨90⟩) 8 (.reg ⟨417⟩)
  | 686 => mad_lo_s32 ⟨419⟩ (.reg ⟨90⟩) 16 (.reg ⟨417⟩)
  | 687 => mad_lo_s32 ⟨420⟩ (.reg ⟨90⟩) 24 (.reg ⟨417⟩)
  | 688 => mad_lo_s32 ⟨421⟩ (.reg ⟨90⟩) 32 (.reg ⟨417⟩)
  | 689 => mad_lo_s32 ⟨422⟩ (.reg ⟨90⟩) 40 (.reg ⟨417⟩)
  | 690 => mad_lo_s32 ⟨423⟩ (.reg ⟨90⟩) 48 (.reg ⟨417⟩)
  | 691 => mad_lo_s32 ⟨424⟩ (.reg ⟨90⟩) 56 (.reg ⟨417⟩)
  | 907 => and_b32 ⟨859⟩ (.reg ⟨1379⟩) 1
  | 908 => shl_b32 ⟨860⟩ (.reg ⟨859⟩) 14
  | 1580 => mad_lo_s32 ⟨1197⟩ (.reg ⟨91⟩) 8 (.reg ⟨1196⟩)
  | 1581 => mad_lo_s32 ⟨1198⟩ (.reg ⟨91⟩) 16 (.reg ⟨1196⟩)
  | 1582 => mad_lo_s32 ⟨1199⟩ (.reg ⟨91⟩) 24 (.reg ⟨1196⟩)
  | 1583 => mad_lo_s32 ⟨1200⟩ (.reg ⟨91⟩) 32 (.reg ⟨1196⟩)
  | 1584 => mad_lo_s32 ⟨1201⟩ (.reg ⟨91⟩) 40 (.reg ⟨1196⟩)
  | 1585 => mad_lo_s32 ⟨1202⟩ (.reg ⟨91⟩) 48 (.reg ⟨1196⟩)
  | 1586 => mad_lo_s32 ⟨1203⟩ (.reg ⟨91⟩) 56 (.reg ⟨1196⟩)
  | 1596 => mad_lo_s32 ⟨1205⟩ (.reg ⟨92⟩) 8 (.reg ⟨1204⟩)
  | 1597 => mad_lo_s32 ⟨1206⟩ (.reg ⟨92⟩) 16 (.reg ⟨1204⟩)
  | 1598 => mad_lo_s32 ⟨1207⟩ (.reg ⟨92⟩) 24 (.reg ⟨1204⟩)
  | 1599 => mad_lo_s32 ⟨1208⟩ (.reg ⟨92⟩) 32 (.reg ⟨1204⟩)
  | 1600 => mad_lo_s32 ⟨1209⟩ (.reg ⟨92⟩) 40 (.reg ⟨1204⟩)
  | 1601 => mad_lo_s32 ⟨1210⟩ (.reg ⟨92⟩) 48 (.reg ⟨1204⟩)
  | 1602 => mad_lo_s32 ⟨1211⟩ (.reg ⟨92⟩) 56 (.reg ⟨1204⟩)
  | 1613 => add_s32 ⟨841⟩ (.reg ⟨860⟩) (.reg ⟨16⟩)
  | 1724 => mad_lo_s32 ⟨1320⟩ (.reg ⟨93⟩) 8 (.reg ⟨1319⟩)
  | 1725 => mad_lo_s32 ⟨1321⟩ (.reg ⟨93⟩) 16 (.reg ⟨1319⟩)
  | 1726 => mad_lo_s32 ⟨1322⟩ (.reg ⟨93⟩) 24 (.reg ⟨1319⟩)
  | 1727 => mad_lo_s32 ⟨1323⟩ (.reg ⟨93⟩) 32 (.reg ⟨1319⟩)
  | 1728 => mad_lo_s32 ⟨1324⟩ (.reg ⟨93⟩) 40 (.reg ⟨1319⟩)
  | 1729 => mad_lo_s32 ⟨1325⟩ (.reg ⟨93⟩) 48 (.reg ⟨1319⟩)
  | 1730 => mad_lo_s32 ⟨1326⟩ (.reg ⟨93⟩) 56 (.reg ⟨1319⟩)
  | _ => .ret

def edits : List Nat := [204, 205, 206, 207, 208, 209, 210, 220, 221, 222, 223, 224, 225, 226, 685, 686, 687, 688, 689, 690, 691, 907, 908, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1613, 1724, 1725, 1726, 1727, 1728, 1729, 1730]

def kind (a : Nat) : Kind := (kinds.drop a).headD Kind.gen

def rem (a : Nat) : Bool :=
  match kind a with
  | Kind.dead _ | Kind.erase => true
  | Kind.copy _ _ => true
  | _ => false

/-- the 4 `c` registers of the changed `mma` -/
def cvec (s : Nat) : Vector Reg32 4 := #v[⟨s⟩, ⟨s⟩, ⟨s⟩, ⟨s⟩]

theorem cvec_get (s : Nat) (i : Nat) (hi : i < 4) : (cvec s)[i] = ⟨s⟩ := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, h => exact absurd h (by omega)

def setC (s : Nat) : Instr → Instr
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops =>
      mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 { ops with c := cvec s }
  | i => i

/-- the instruction of kernel B for instruction `a` of kernel A (if B has it) -/
def tr (a : Nat) (i : Instr) : Instr :=
  match kind a with
  | Kind.adj v => replacement v
  | Kind.cmma s => setC s i
  | _ => i

def optK : List Kind → List Instr → List Instr
  | _, [] => []
  | ks, i :: is =>
    match ks.headD Kind.gen with
    | Kind.dead _ | Kind.erase => optK ks.tail is
    | Kind.copy _ _ => optK ks.tail is
    | Kind.adj v => replacement v :: optK ks.tail is
    | Kind.cmma s => setC s i :: optK ks.tail is
    | _ => i :: optK ks.tail is

def optFrom (a : Nat) (l : List Instr) : List Instr := optK (kinds.drop a) l

theorem optFrom_nil (a : Nat) : optFrom a [] = [] := by
  unfold optFrom optK; rfl

theorem optK_aux (k : Kind) (X : List Instr) (i : Instr) :
    (match k with
      | Kind.dead _ | Kind.erase => X
      | Kind.copy _ _ => X
      | Kind.adj v => replacement v :: X
      | Kind.cmma s => setC s i :: X
      | _ => i :: X) =
    if (match k with
        | Kind.dead _ | Kind.erase => true
        | Kind.copy _ _ => true
        | _ => false) = true then X
    else (match k with
        | Kind.adj v => replacement v
        | Kind.cmma s => setC s i
        | _ => i) :: X := by
  cases k <;> simp

theorem optFrom_cons (a : Nat) (i : Instr) (is : List Instr) :
    optFrom a (i :: is) = if rem a then optFrom (a + 1) is else tr a i :: optFrom (a + 1) is := by
  simp only [optFrom, optK, rem, tr, kind, List.tail_drop]
  exact optK_aux _ _ _

def fK : List Kind → Nat → Nat
  | _, 0 => 0
  | ks, k + 1 =>
    (match ks.headD Kind.gen with
      | Kind.dead _ | Kind.erase => 0
      | Kind.copy _ _ => 0
      | _ => 1) + fK ks.tail k

def fFrom (a k : Nat) : Nat := fK (kinds.drop a) k

theorem fFrom_zero (a : Nat) : fFrom a 0 = 0 := by
  simp only [fFrom, fK]

theorem fK_aux (k : Kind) (n : Nat) :
    (match k with
      | Kind.dead _ | Kind.erase => 0
      | Kind.copy _ _ => 0
      | _ => 1) + n =
    (if (match k with
        | Kind.dead _ | Kind.erase => true
        | Kind.copy _ _ => true
        | _ => false) = true then 0 else 1) + n := by
  cases k <;> rfl

theorem fFrom_cons (a k : Nat) :
    fFrom a (k + 1) = (if rem a then 0 else 1) + fFrom (a + 1) k := by
  simp only [fFrom, fK, rem, kind, List.tail_drop]
  exact fK_aux _ _

def f (a : Nat) : Nat := fFrom 0 a

def prior := optFrom 0 flashAttention

theorem B_eq : prior = optFrom 0 flashAttention := by rfl

theorem B_length : prior.length = 1735 := by decide +kernel

theorem f_len : f 1868 = 1735 := by decide +kernel

theorem fFrom_succ (k : Nat) : ∀ a, fFrom a (k + 1) = fFrom a k + (if rem (a + k) then 0 else 1) := by
  induction k with
  | zero => intro a; simp [fFrom_cons, fFrom_zero]
  | succ k ih =>
    intro a
    have e1 : fFrom a (k + 1 + 1) = (if rem a then 0 else 1) + fFrom (a + 1) (k + 1) :=
      fFrom_cons _ _
    have e2 : fFrom a (k + 1) = (if rem a then 0 else 1) + fFrom (a + 1) k := fFrom_cons _ _
    rw [e1, e2, ih (a + 1), show a + 1 + k = a + (k + 1) by omega]
    omega

theorem f_succ (a : Nat) : f (a + 1) = f a + (if rem a then 0 else 1) := by
  have := fFrom_succ a 0
  simpa [f] using this

theorem f_mono (a b : Nat) (h : a ≤ b) : f a ≤ f b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hb : a = b + 1
    · subst hb; exact Nat.le_refl _
    · have := ih (by omega)
      rw [f_succ]; omega

theorem optFrom_get : ∀ (l : List Instr) (a k : Nat) (i : Instr), l[k]? = some i →
    rem (a + k) = false → (optFrom a l)[fFrom a k]? = some (tr (a + k) i) := by
  intro l
  induction l with
  | nil => intro a k i h; simp at h
  | cons x xs ih =>
    intro a k i h hr
    cases k with
    | zero =>
      simp at h; subst h
      simp only [Nat.add_zero] at hr
      simp [optFrom_cons, fFrom_zero, hr]
    | succ k =>
      simp at h
      have hr' : rem (a + 1 + k) = false := by rw [← hr]; congr 1; omega
      have := ih (a + 1) k i h hr'
      rw [show a + 1 + k = a + (k + 1) by omega] at this
      cases hra : rem a with
      | true => simp [optFrom_cons, fFrom_cons, hra, this]
      | false =>
        simp only [optFrom_cons, fFrom_cons, hra, Bool.false_eq_true, ite_false]
        rw [Nat.add_comm 1, List.getElem?_cons_succ]; exact this

theorem B_get {a : Nat} {i : Instr} (h : flashAttention[a]? = some i) (hr : rem a = false) :
    prior[f a]? = some (tr a i) := by
  have := optFrom_get flashAttention 0 a i h (by simpa using hr)
  rw [B_eq]
  simpa [f] using this

theorem f_keep {a : Nat} (h : rem a = false) : f (a + 1) = f a + 1 := by
  rw [f_succ, h]; rfl

theorem f_drop {a : Nat} (h : rem a = true) : f (a + 1) = f a := by
  rw [f_succ, h]; rfl

/-! ## the relation between a warp of A and a warp of B -/

/-- relation between the state of a warp of A at instruction `a` and of the same warp of B:
all is equal but the registers that the removed `mov` write, and a copy that is in use has in A
the value that its source register has in B -/
structure Rs (a : Nat) (sA sB : State) : Prop where
  eq : StEq (fun _ => false) (ig a) sA sB
  cp : ∀ w, w ∈ cwins → cAct w a = true →
    ∀ l, (sA.warp l).r32 ⟨w.2.1⟩ = (sB.warp l).r32 ⟨w.2.2.1⟩

theorem ig_true {a : Nat} {r : Reg32} (h : ig a r = true) :
    ∃ w, w ∈ wins ∧ w.2.1 = r.id ∧ actW w a = true := by
  simp only [ig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨w, hw, h1, h2⟩ := h
  exact ⟨w, hw, h1, h2⟩

theorem ig_of {a : Nat} {r : Reg32} {w : Nat × Nat × Nat} (hw : w ∈ wins) (h1 : w.2.1 = r.id)
    (h2 : actW w a = true) : ig a r = true := by
  simp only [ig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨w, hw, h1, h2⟩

/-- each window that is open at `a` is open at `a'` -/
def igSub (a a' : Nat) : Bool := wins.all fun w => !actW w a || actW w a'

theorem igSub_imp {a a' : Nat} (h : igSub a a' = true) (r : Reg32) (hr : ig a' r = false) :
    ig a r = false := by
  cases hx : ig a r with
  | false => rfl
  | true =>
    obtain ⟨w, hw, h1, h2⟩ := ig_true hx
    have := List.all_eq_true.1 h w hw
    rw [h2] at this
    rw [ig_of hw h1 (by simpa using this)] at hr
    cases hr

theorem Rs.of_noC {a : Nat} {sA sB : State} (h : StEq (fun _ => false) (ig a) sA sB)
    (hn : noC a = true) : Rs a sA sB :=
  ⟨h, fun w hw hact => by
    have := List.all_eq_true.1 hn w hw
    rw [hact] at this; cases this⟩

theorem Rs.weaken {a a' : Nat} {sA sB : State} (h : Rs a sA sB) (hs : igSub a a' = true)
    (hn : noC a' = true) : Rs a' sA sB := Rs.of_noC (StEq.mono (igSub_imp hs) h.eq) hn

theorem Rs.init (s : State) : Rs 0 s s :=
  ⟨⟨fun l => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, rfl⟩,
    fun w _ hact => by simp [cAct] at hact⟩

theorem Rs.stable {a : Nat} {sA sB : State} (sh : SharedMem) (gl : GlobalMem) (h : Rs a sA sB) :
    Rs a { sA with shared := sh, global := gl } { sB with shared := sh, global := gl } :=
  ⟨⟨h.eq.lane, rfl, rfl, h.eq.async, h.eq.params⟩, h.cp⟩

/-- step of an instruction that is the same in A and in B -/
theorem gen_step (ar : Arith) {a : Nat} {i : Instr} {sA sB : State} (hR : Rs a sA sB)
    (hsafe : i.safe (fun _ => false) (ig a) = true) (hsub : igSub a (a + 1) = true)
    (hn : noC (a + 1) = true) : Rs (a + 1) (step ar i sA) (step ar i sB) :=
  Rs.of_noC (StEq.mono (igSub_imp hsub) (stepActive_congr ar i _ _ _ hsafe hR.eq)) hn

def jumpOK (a : Nat) (i : Instr) : Bool :=
  match i.core with
  | bra t | bra_uni t =>
    (match findLabel flashAttention t with
     | some a' => (findLabel prior t == some (f a')) && igSub a a' && noC a'
     | none => false)
  | _ => true

theorem jumpOK_use {a a' : Nat} {i : Instr} {t : Label} (h : jumpOK a i = true)
    (hc : i.core = bra t ∨ i.core = bra_uni t) (hf : findLabel flashAttention t = some a') :
    (findLabel prior t = some (f a') ∧ igSub a a' = true) ∧ noC a' = true := by
  unfold jumpOK at h
  rcases hc with hc | hc <;> rw [hc] at h <;>
    simp only [hf, Bool.and_eq_true, beq_iff_eq] at h <;> exact h

theorem jumpOK_label {a : Nat} {i : Instr} {t : Label} (h : jumpOK a i = true)
    (hc : i.core = bra t ∨ i.core = bra_uni t) : ∃ a', findLabel flashAttention t = some a' := by
  unfold jumpOK at h
  cases hf : findLabel flashAttention t with
  | some a' => exact ⟨a', rfl⟩
  | none => rcases hc with hc | hc <;> rw [hc] at h <;> simp [hf] at h

theorem onActive_true {α : Type} (a b : Fin 32 → α) : onActive (fun _ => true) a b = b := by
  funext l; simp [onActive]

def isMovImm (i : Instr) (d : Nat) : Bool :=
  match i with
  | mov_u32 dst (MovSrc32.src (Src.imm _)) => dst == (⟨d⟩ : Reg32)
  | _ => false

theorem isMovImm_eff (ar : Arith) {i : Instr} {d : Nat} (h : isMovImm i d = true) (s : State) :
    i.plain = true ∧
    ∃ v, step ar i s = { s with warp := fun l => LaneState.set32 (s.warp l) ⟨d⟩ v } := by
  unfold isMovImm at h
  split at h
  · next dst v =>
    simp only [beq_iff_eq] at h
    refine ⟨rfl, v, ?_⟩
    simp only [step, stepActive, MovSrc32.read, Src.read, h, onActive_true]
  · cases h

/-- A writes a register that is not read before the next write: B does no step -/
theorem dead_step (ar : Arith) {a : Nat} {i : Instr} {d : Nat} {sA sB : State}
    (hR : Rs a sA sB) (hi : isMovImm i d = true) (hd : ig (a + 1) ⟨d⟩ = true)
    (hsub : igSub a (a + 1) = true) (hn : noC (a + 1) = true) : Rs (a + 1) (step ar i sA) sB := by
  obtain ⟨_, v, heff⟩ := isMovImm_eff ar hi sA
  have h' := StEq.mono (igSub_imp hsub) hR.eq
  rw [heff]
  exact Rs.of_noC
    ⟨fun l => LaneEq.set32_left (h'.lane l) _ hd, h'.shared, h'.global, h'.async, h'.params⟩ hn

def isCopy (i : Instr) (d s : Nat) : Bool :=
  match i with
  | mov_b32 dst (Src.reg src) => dst == (⟨d⟩ : Reg32) && src == (⟨s⟩ : Reg32)
  | _ => false

theorem isCopy_eff (ar : Arith) {i : Instr} {d s : Nat} (h : isCopy i d s = true) (st : State) :
    i.plain = true ∧ step ar i st =
      { st with warp := fun l => LaneState.set32 (st.warp l) ⟨d⟩ ((st.warp l).r32 ⟨s⟩) } := by
  unfold isCopy at h
  split at h
  · next dst src =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨rfl, ?_⟩
    simp only [step, stepActive, Src.read, h.1, h.2, onActive_true]
  · cases h

/-- the copies that are in use after the `mov` at `a`: this copy, or a copy of a different
register that was in use before -/
def copyOK (a d s : Nat) : Bool :=
  cwins.all fun w => !cAct w (a + 1) || (w.2.1 == d && w.2.2.1 == s) ||
    (cAct w a && w.2.1 != d)

/-- A copies a register: B does no step -/
theorem copy_step (ar : Arith) {a : Nat} {i : Instr} {d s : Nat} {sA sB : State}
    (hR : Rs a sA sB) (hi : isCopy i d s = true) (hd : ig (a + 1) ⟨d⟩ = true)
    (hs : ig a ⟨s⟩ = false) (hsub : igSub a (a + 1) = true) (hok : copyOK a d s = true) :
    Rs (a + 1) (step ar i sA) sB := by
  obtain ⟨_, heff⟩ := isCopy_eff ar hi sA
  have h' := StEq.mono (igSub_imp hsub) hR.eq
  rw [heff]
  refine ⟨⟨fun l => LaneEq.set32_left (h'.lane l) _ hd, h'.shared, h'.global, h'.async,
    h'.params⟩, fun w hw hact l => ?_⟩
  have := List.all_eq_true.1 hok w hw
  simp only [hact, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at this
  simp only [set32_r32]
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, ite_eq_left rfl]
    exact (hR.eq.lane l).r32 _ hs
  · rw [ite_eq_right (by intro e; apply h2; exact congrArg Reg.id e)]
    exact hR.cp w hw h1 l

def ldgParts : Instr → Option (Vector Reg32 4 × Addr 64)
  | ld_global_v4_b32 dst addr => some (dst, addr)
  | _ => none

theorem ldgParts_eq {i : Instr} {dst : Vector Reg32 4} {addr : Addr 64}
    (h : ldgParts i = some (dst, addr)) : i = ld_global_v4_b32 dst addr := by
  unfold ldgParts at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · cases h

/-- each window that is open at `a` is open at `a + 1` or its register is written by the load -/
def ldgOK (a : Nat) (dst : Vector Reg32 4) : Bool :=
  wins.all fun w => !actW w a || actW w (a + 1) ||
    (dst[0].id == w.2.1 || dst[1].id == w.2.1 || dst[2].id == w.2.1 || dst[3].id == w.2.1)

theorem ldgOK_use {a : Nat} {dst : Vector Reg32 4} (hok : ldgOK a dst = true) (r : Reg32)
    (hr : ig (a + 1) r = false) :
    ig a r = false ∨ (r == dst[0] || r == dst[1] || r == dst[2] || r == dst[3]) = true := by
  cases hx : ig a r with
  | false => exact Or.inl rfl
  | true =>
    right
    obtain ⟨w, hw, h1, h2⟩ := ig_true hx
    have := List.all_eq_true.1 hok w hw
    simp only [h2, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h3 | h3
    · rw [ig_of hw h1 h3] at hr; cases hr
    · have hreg : ∀ k : Reg32, k.id = w.2.1 → r = k := by
        intro k hk; cases r; cases k; simp only at h1 hk; simp only [Reg.mk.injEq]; omega
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases h3 with ((h3 | h3) | h3) | h3
      · exact Or.inl (Or.inl (Or.inl (hreg _ h3)))
      · exact Or.inl (Or.inl (Or.inr (hreg _ h3)))
      · exact Or.inl (Or.inr (hreg _ h3))
      · exact Or.inr (hreg _ h3)

theorem ldg_step (ar : Arith) {a : Nat} {dst : Vector Reg32 4} {addr : Addr 64} {sA sB : State}
    (hR : Rs a sA sB) (hok : ldgOK a dst = true) (hn : noC (a + 1) = true) :
    Rs (a + 1) (step ar (ld_global_v4_b32 dst addr) sA) (step ar (ld_global_v4_b32 dst addr) sB) := by
  refine Rs.of_noC (StEq.mono (fun r hr => ?_) (ldg_congr ar dst addr hR.eq)) hn
  rcases ldgOK_use hok r hr with h | h
  · simp [h]
  · simp only [h, Bool.not_true, Bool.and_false]

def mmaParts : Instr → Option MmaOperands
  | mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops => some ops
  | _ => none

theorem mmaParts_eq {i : Instr} {ops : MmaOperands} (h : mmaParts i = some ops) :
    i = mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops := by
  unfold mmaParts at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [h]
  · cases h

/-- each `c` register of the `mma` is the register `s`, or a copy of `s` that is in use -/
def cOK (a : Nat) (c : Vector Reg32 4) (s : Nat) : Bool :=
  (List.finRange 4).all fun k => (c[k] == (⟨s⟩ : Reg32) && !ig a ⟨s⟩) ||
    cwins.any fun w => cAct w a && w.2.1 == c[k].id && w.2.2.1 == s

/-- A does `mma` with copies of register `s` as `c`: B does `mma` with `s` as `c` -/
theorem mma_step (ar : Arith) {a s : Nat} {ops : MmaOperands} {sA sB : State}
    (hR : Rs a sA sB) (ha : vok (ig a) ops.a = true) (hb : vok (ig a) ops.b = true)
    (hc : cOK a ops.c s = true) (hok : ldgOK a ops.d = true) (hn : noC (a + 1) = true) :
    Rs (a + 1) (step ar (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops) sA)
      (step ar (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 { ops with c := cvec s }) sB) := by
  refine Rs.of_noC (mma_congr ar ops (cvec s) hR.eq ha hb (fun l i hi => ?_) (ldgOK_use hok)) hn
  rw [cvec_get s i hi]
  have := List.all_eq_true.1 hc ⟨i, hi⟩ (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.any_eq_true] at this
  rcases this with ⟨h1, h2⟩ | ⟨w, hw, ⟨h1, h2⟩, h3⟩
  · have e : ops.c[i] = (⟨s⟩ : Reg32) := h1
    rw [e]
    exact (hR.eq.lane l).r32 _ h2
  · have e : ops.c[i] = (⟨w.2.1⟩ : Reg32) := by
      have h2' : w.2.1 = (ops.c[i]).id := h2
      rw [h2']
    rw [e, ← h3]
    exact hR.cp w hw h1 l

def unused (a : Nat) (i : Instr) : Bool :=
  match i with
  | mov_b32 d _ | or_b32 d _ _ | selp_b32 d _ _ _ | add_s32 d _ _ | shl_b32 d _ _ => ig (a+1) d
  | setp_gt_s32 d _ _ => !liveP d
  | _ => false

theorem inactive (ar : Arith) {a : Nat} {i : Instr} {t s : State} (hr : Rs a t s)
    (h : unused a i = true ∧ igSub a (a+1) = true ∧ noC (a+1) = true) :
    i.plain = true ∧ Rs (a+1) (step ar i t) s := by
  obtain ⟨hu,hs,hn⟩ := h
  have he := StEq.mono (igSub_imp hs) hr.eq
  cases i <;> simp [unused] at hu
  case setp_gt_s32 d u v =>
    refine ⟨rfl,Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ hn⟩
    have hl := he.lane l
    refine ⟨hl.r16,hl.r32,hl.r64,hl.special,?_⟩
    intro p hp;have hn : p ≠ d := by rintro rfl;rw [hp] at hu;cases hu
    simp only [step,stepActive,onActive,ite_true,setPred_pred,hn,ite_false,hl.pred _ hp]
  all_goals
    refine ⟨rfl,Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ hn⟩
    simp only [step,stepActive,onActive,ite_true]
    exact LaneEq.set32_left (he.lane l) _ hu

theorem liveControl {a : Nat} {t s : State} (hr : Rs a t s) (i : Instr)
    (hs : i.safe (fun _ => false) (ig a) = true) (hn : (i.plain || i.noShfl) = true) :
    i.control t.warp = i.control s.warp := by
  rcases Bool.or_eq_true_iff.1 hn with hp | hp
  · rw [control_plain i t.warp hp,control_plain i s.warp hp]
  have he : ∀ j : Instr, ∀ act, j.safe (fun _ => false) (ig a) = true →
      j.lanes t.warp act = j.lanes s.warp act := by
    intro j;induction j with
    | guard p j ih | guard_not p j ih =>
      intro act h;simp only [Instr.safe,Bool.and_eq_true] at h
      simp only [Instr.lanes,fun l => (hr.eq.lane l).pred p h.1];exact ih _ h.2
    | _ => intro _ _;rfl
  unfold Instr.control;rw [he i _ hs]
  unfold Instr.noShfl at hp;split <;> first | rfl | simp_all

/-! ## the check of all instructions of kernel A -/

def chkK (kd : Kind) (a : Nat) (i : Instr) : Bool :=
  match kd with
  | Kind.erase => unused a i && (igSub a (a+1) && noC (a+1))
  | Kind.adj v => v == a && edits.contains a && i.plain && (replacement v).plain && igSub a (a+1)
  | Kind.gen =>
      i.safe (fun _ => false) (ig a) && igSub a (a + 1) && jumpOK a i && (i.plain || i.noShfl) &&
        noC (a + 1)
  | Kind.dead d => isMovImm i d && ig (a + 1) ⟨d⟩ && igSub a (a + 1) && noC (a + 1)
  | Kind.copy d s =>
      isCopy i d s && ig (a + 1) ⟨d⟩ && !ig a ⟨s⟩ && igSub a (a + 1) && copyOK a d s
  | Kind.ldg =>
      match ldgParts i with
      | some (dst, _) => ldgOK a dst && noC (a + 1)
      | none => false
  | Kind.cmma s =>
      match mmaParts i with
      | some ops => vok (ig a) ops.a && vok (ig a) ops.b && cOK a ops.c s && ldgOK a ops.d &&
          noC (a + 1)
      | none => false

def chk (a : Nat) (i : Instr) : Bool := chkK (kind a) a i

/-- `chkK` for each instruction of a list, with its kind from a list of kinds -/
def allZ : Nat → List Kind → List Instr → Bool
  | _, _, [] => true
  | a, ks, i :: is => chkK (ks.headD Kind.gen) a i && allZ (a + 1) ks.tail is

theorem drop_tail' (ks : List Kind) (k : Nat) : ks.tail.drop k = ks.drop (k + 1) := by
  cases ks <;> simp

theorem allZ_get : ∀ (l : List Instr) (ks : List Kind) (a : Nat), allZ a ks l = true →
    ∀ (k : Nat) (i : Instr), l[k]? = some i →
      chkK ((ks.drop k).headD Kind.gen) (a + k) i = true := by
  intro l
  induction l with
  | nil => intro ks a _ k i hk; simp at hk
  | cons x xs ih =>
    intro ks a h k i hk
    simp only [allZ, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simpa using h.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have := ih ks.tail (a + 1) h.2 k i hk
      rw [drop_tail', show a + 1 + k = a + (k + 1) by omega] at this
      exact this

theorem chk_all : allZ 0 kinds flashAttention = true := by decide +kernel

theorem chk_get {a : Nat} {i : Instr} (h : flashAttention[a]? = some i) : chk a i = true := by
  have := allZ_get flashAttention kinds 0 chk_all a i h
  simpa [chk, kind] using this

/-! ## the simulation of kernel A by kernel B -/

theorem tr_of_gen {a : Nat} (i : Instr) (h : kind a = Kind.gen) : tr a i = i := by
  simp only [tr, h]

theorem tr_of_ldg {a : Nat} (i : Instr) (h : kind a = Kind.ldg) : tr a i = i := by
  simp only [tr, h]

theorem tr_of_cmma {a s : Nat} (ops : MmaOperands) (h : kind a = Kind.cmma s) :
    tr a (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops) =
      mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 { ops with c := cvec s } := by
  simp only [tr, h, setC]

/-- one step of a warp of A: B does the related step or no step -/
theorem adjusted {ar : Arith} {a : Nat} {t s : State} {i : Instr}
    (run : Run ar a t) (hr : Rs a t s) (hk : flashAttention[a]? = some i)
    (hx : edits.contains a = true) (hs : igSub a (a+1) = true) :
    Rs (a+1) (step ar i t) (step ar (replacement a) s) := by
  have he := StEq.mono (igSub_imp hs) hr.eq
  simp [edits] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [FA.k204] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad204 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨230⟩ (by decide +kernel)];rfl
  · rw [FA.k205] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad205 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨230⟩ (by decide +kernel)];rfl
  · rw [FA.k206] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad206 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨230⟩ (by decide +kernel)];rfl
  · rw [FA.k207] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad207 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨230⟩ (by decide +kernel)];rfl
  · rw [FA.k208] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad208 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨230⟩ (by decide +kernel)];rfl
  · rw [FA.k209] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad209 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨230⟩ (by decide +kernel)];rfl
  · rw [FA.k210] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad210 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨230⟩ (by decide +kernel)];rfl
  · rw [FA.k220] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad220 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨238⟩ (by decide +kernel)];rfl
  · rw [FA.k221] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad221 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨238⟩ (by decide +kernel)];rfl
  · rw [FA.k222] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad222 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨238⟩ (by decide +kernel)];rfl
  · rw [FA.k223] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad223 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨238⟩ (by decide +kernel)];rfl
  · rw [FA.k224] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad224 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨238⟩ (by decide +kernel)];rfl
  · rw [FA.k225] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad225 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨238⟩ (by decide +kernel)];rfl
  · rw [FA.k226] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad226 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨238⟩ (by decide +kernel)];rfl
  · rw [FA.k685] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad685 run l, (hr.eq.lane l).r32 ⟨90⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨417⟩ (by decide +kernel)];rfl
  · rw [FA.k686] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad686 run l, (hr.eq.lane l).r32 ⟨90⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨417⟩ (by decide +kernel)];rfl
  · rw [FA.k687] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad687 run l, (hr.eq.lane l).r32 ⟨90⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨417⟩ (by decide +kernel)];rfl
  · rw [FA.k688] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad688 run l, (hr.eq.lane l).r32 ⟨90⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨417⟩ (by decide +kernel)];rfl
  · rw [FA.k689] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad689 run l, (hr.eq.lane l).r32 ⟨90⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨417⟩ (by decide +kernel)];rfl
  · rw [FA.k690] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad690 run l, (hr.eq.lane l).r32 ⟨90⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨417⟩ (by decide +kernel)];rfl
  · rw [FA.k691] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad691 run l, (hr.eq.lane l).r32 ⟨90⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨417⟩ (by decide +kernel)];rfl
  · rw [FA.k907] at hk;cases hk
    simp only [replacement]
    refine ⟨⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩,?_⟩
    · simp only [step,stepActive,onActive,ite_true]
      exact LaneEq.set32_right (LaneEq.set32_left (he.lane l) _ (by decide +kernel)) _ (by decide +kernel)
    · intro w hw ha l
      have hh : cwins.all (fun w => !cAct w 908 || (w.2.1 == 1360 && w.2.2.1 == 859)) = true := by decide +kernel
      have hh' := List.all_eq_true.mp hh _ hw;simp [ha] at hh'
      simp only [hh'.1,hh'.2,step,stepActive,onActive,ite_true,set32_r32,Src.read,ite_eq_left rfl]
      rw [bank run l,(hr.eq.lane l).r32 ⟨1379⟩ (by decide +kernel)];rfl
  · rw [FA.k908] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    have hc : (t.warp l).r32 ⟨1360⟩ = (s.warp l).r32 ⟨859⟩ := hr.cp (907,1360,859,908) (by simp [cwins]) (by decide) l
    rw [e156 run (by decide),e907 run (by decide),hc];simp
  · rw [FA.k1580] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1580 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1196⟩ (by decide +kernel)];rfl
  · rw [FA.k1581] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1581 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1196⟩ (by decide +kernel)];rfl
  · rw [FA.k1582] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1582 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1196⟩ (by decide +kernel)];rfl
  · rw [FA.k1583] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1583 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1196⟩ (by decide +kernel)];rfl
  · rw [FA.k1584] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1584 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1196⟩ (by decide +kernel)];rfl
  · rw [FA.k1585] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1585 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1196⟩ (by decide +kernel)];rfl
  · rw [FA.k1586] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1586 run l, (hr.eq.lane l).r32 ⟨91⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1196⟩ (by decide +kernel)];rfl
  · rw [FA.k1596] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1596 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1204⟩ (by decide +kernel)];rfl
  · rw [FA.k1597] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1597 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1204⟩ (by decide +kernel)];rfl
  · rw [FA.k1598] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1598 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1204⟩ (by decide +kernel)];rfl
  · rw [FA.k1599] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1599 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1204⟩ (by decide +kernel)];rfl
  · rw [FA.k1600] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1600 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1204⟩ (by decide +kernel)];rfl
  · rw [FA.k1601] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1601 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1204⟩ (by decide +kernel)];rfl
  · rw [FA.k1602] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1602 run l, (hr.eq.lane l).r32 ⟨92⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1204⟩ (by decide +kernel)];rfl
  · rw [FA.k1613] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [parity run l,(hr.eq.lane l).r32 ⟨860⟩ (by decide +kernel),(hr.eq.lane l).r32 ⟨16⟩ (by decide +kernel)]
  · rw [FA.k1724] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1724 run l, (hr.eq.lane l).r32 ⟨93⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1319⟩ (by decide +kernel)];rfl
  · rw [FA.k1725] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1725 run l, (hr.eq.lane l).r32 ⟨93⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1319⟩ (by decide +kernel)];rfl
  · rw [FA.k1726] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1726 run l, (hr.eq.lane l).r32 ⟨93⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1319⟩ (by decide +kernel)];rfl
  · rw [FA.k1727] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1727 run l, (hr.eq.lane l).r32 ⟨93⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1319⟩ (by decide +kernel)];rfl
  · rw [FA.k1728] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1728 run l, (hr.eq.lane l).r32 ⟨93⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1319⟩ (by decide +kernel)];rfl
  · rw [FA.k1729] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1729 run l, (hr.eq.lane l).r32 ⟨93⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1319⟩ (by decide +kernel)];rfl
  · rw [FA.k1730] at hk;cases hk
    simp only [replacement]
    refine Rs.of_noC ⟨fun l => ?_,he.shared,he.global,he.async,he.params⟩ (by decide +kernel)
    simp only [step,stepActive,onActive,ite_true,Src.read]
    apply LaneEq.set32 (he.lane l)
    rw [mad1730 run l, (hr.eq.lane l).r32 ⟨93⟩ (by decide +kernel), (hr.eq.lane l).r32 ⟨1319⟩ (by decide +kernel)];rfl

theorem sim_step (ar : Arith) (a : Nat) (sA sB : State) (pA : Pos) (sA' : State)
    (run : Run ar a sA) (hR : Rs a sA sB) (hw : warpStep ar flashAttention a sA = some (pA, sA')) :
    (pA = ⟨a + 1, Status.running⟩ ∧ f (a + 1) = f a ∧ Rs (a + 1) sA' sB) ∨
    (∃ sB', warpStep ar prior (f a) sB = some (⟨f pA.pc, pA.status⟩, sB') ∧
       sA'.shared = sB'.shared ∧ sA'.global = sB'.global ∧
       match pA.status with
       | Status.running => Rs pA.pc sA' sB'
       | Status.waiting => f (a + 1) = f a + 1 ∧ Rs (a + 1) sA' sB'
       | Status.done => True) := by
  obtain ⟨i, hk, hcase⟩ := warpStep_cases hw
  have hc := chk_get hk
  unfold chk chkK at hc
  cases hkind : kind a with
  | erase =>
    rw [hkind] at hc;simp only [Bool.and_eq_true] at hc
    obtain ⟨hp,hh⟩ := inactive ar hR hc
    rw [warpStep_next hk (control_plain _ _ hp)] at hw;cases hw
    exact .inl ⟨rfl,f_drop (by simp [rem,hkind]),hh⟩
  | adj v =>
    rw [hkind] at hc;simp only [Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨rfl,hx⟩,hp⟩,hp'⟩,hs⟩ := hc
    rw [warpStep_next hk (control_plain _ _ hp)] at hw;cases hw
    have hm : rem v = false := by simp [rem,hkind]
    have hb := B_get hk hm;rw [tr,hkind] at hb
    have ht := adjusted run hR hk hx hs
    refine .inr ⟨_,?_,ht.eq.shared,ht.eq.global,ht⟩
    rw [warpStep_next hb (control_plain _ _ hp')];simp [f_keep hm]
  | gen =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hsafe, hsub⟩, hjump⟩, hpl⟩, hn⟩ := hc
    have hctl : i.control sA.warp = i.control sB.warp := liveControl hR i hsafe hpl
    have hrem : rem a = false := by simp only [rem, hkind]
    have hB := B_get hk hrem
    rw [tr_of_gen i hkind] at hB
    right
    rcases hcase with ⟨hctlA, rfl, rfl⟩ | ⟨hctlA, rfl, rfl⟩ | ⟨t, a', hctlA, hf, rfl, rfl⟩ |
      ⟨hctlA, rfl, rfl⟩
    · exact ⟨sB, warpStep_stop hB (hctl ▸ hctlA), hR.eq.shared, hR.eq.global, trivial⟩
    · exact ⟨sB, warpStep_sync hB (hctl ▸ hctlA), hR.eq.shared, hR.eq.global, f_keep hrem,
        hR.weaken hsub hn⟩
    · obtain ⟨⟨hfB, hsub'⟩, hn'⟩ := jumpOK_use hjump (control_jump_core i _ t hctlA) hf
      exact ⟨sB, warpStep_jump hB (hctl ▸ hctlA) hfB, hR.eq.shared, hR.eq.global,
        hR.weaken hsub' hn'⟩
    · have hR' := gen_step ar hR hsafe hsub hn
      refine ⟨step ar i sB, ?_, hR'.eq.shared, hR'.eq.global, hR'⟩
      rw [warpStep_next hB (hctl ▸ hctlA)]
      simp only [f_keep hrem]
  | dead d =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hmov, hd⟩, hsub⟩, hn⟩ := hc
    have hrem : rem a = true := by simp only [rem, hkind]
    have hpl : i.control sA.warp = some Control.next :=
      control_plain _ _ (isMovImm_eff ar hmov sA).1
    left
    rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · exact ⟨rfl, f_drop hrem, dead_step ar hR hmov hd hsub hn⟩
  | copy d s =>
    rw [hkind] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hmov, hd⟩, hs⟩, hsub⟩, hok⟩ := hc
    have hrem : rem a = true := by simp only [rem, hkind]
    have hpl : i.control sA.warp = some Control.next :=
      control_plain _ _ (isCopy_eff ar hmov sA).1
    left
    rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · rw [hpl] at hctlA; cases hctlA
    · exact ⟨rfl, f_drop hrem, copy_step ar hR hmov hd hs hsub hok⟩
  | ldg =>
    rw [hkind] at hc
    have hrem : rem a = false := by simp only [rem, hkind]
    have hB := B_get hk hrem
    rw [tr_of_ldg i hkind] at hB
    cases hparts : ldgParts i with
    | none => rw [hparts] at hc; cases hc
    | some q =>
      obtain ⟨dst, addr⟩ := q
      rw [hparts] at hc
      simp only [Bool.and_eq_true] at hc
      have hi := ldgParts_eq hparts
      subst hi
      have hplA : (ld_global_v4_b32 dst addr).control sA.warp = some Control.next :=
        control_plain _ _ rfl
      have hplB : (ld_global_v4_b32 dst addr).control sB.warp = some Control.next :=
        control_plain _ _ rfl
      right
      rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · have hR' := ldg_step ar (addr := addr) hR hc.1 hc.2
        refine ⟨step ar (ld_global_v4_b32 dst addr) sB, ?_, hR'.eq.shared, hR'.eq.global, hR'⟩
        rw [warpStep_next hB hplB]
        simp only [f_keep hrem]
  | cmma s =>
    rw [hkind] at hc
    have hrem : rem a = false := by simp only [rem, hkind]
    have hB := B_get hk hrem
    cases hparts : mmaParts i with
    | none => rw [hparts] at hc; cases hc
    | some ops =>
      rw [hparts] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨ha, hb⟩, hcc⟩, hok⟩, hn⟩ := hc
      have hi := mmaParts_eq hparts
      subst hi
      rw [tr_of_cmma ops hkind] at hB
      have hplA : (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32 ops).control sA.warp =
          some Control.next := control_plain _ _ rfl
      have hplB : (mma_sync_aligned_m16n8k16_row_col_f32_f16_f16_f32
          { ops with c := cvec s }).control sB.warp = some Control.next := control_plain _ _ rfl
      right
      rcases hcase with ⟨hctlA, _⟩ | ⟨hctlA, _⟩ | ⟨t, a', hctlA, _⟩ | ⟨_, rfl, rfl⟩
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · rw [hplA] at hctlA; cases hctlA
      · have hR' := mma_step ar hR ha hb hcc hok hn
        refine ⟨_, ?_, hR'.eq.shared, hR'.eq.global, hR'⟩
        rw [warpStep_next hB hplB]
        simp only [f_keep hrem]

/-- if the step of B is possible, then the step of A is possible -/
theorem prog_step (ar : Arith) (a : Nat) (sA sB : State) (hR : Rs a sA sB)
    (hB : warpStep ar prior (f a) sB ≠ none) : warpStep ar flashAttention a sA ≠ none := by
  cases hk : flashAttention[a]? with
  | none =>
    exfalso; apply hB
    have hlen : 1868 ≤ a := by
      have := List.getElem?_eq_none_iff.1 hk
      rw [flashAttention_length] at this; exact this
    have hfa := f_mono 1868 a hlen
    rw [f_len] at hfa
    have hnone : prior[f a]? = none := by
      rw [List.getElem?_eq_none_iff, B_length]; exact hfa
    simp [warpStep, hnone]
  | some i =>
    have hc := chk_get hk
    unfold chk chkK at hc
    cases hkind : kind a with
    | erase | adj _ =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      have hp : i.plain = true := by first | exact hc.1.1.2 | exact (inactive ar hR hc).1
      rw [warpStep_next hk (control_plain _ _ hp)];simp
    | gen =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hsafe, hsub⟩, hjump⟩, hpl⟩, hn⟩ := hc
      have hctl : i.control sA.warp = i.control sB.warp := liveControl hR i hsafe hpl
      have hrem : rem a = false := by simp only [rem, hkind]
      have hBg := B_get hk hrem
      rw [tr_of_gen i hkind] at hBg
      cases hcB : i.control sB.warp with
      | none => exfalso; apply hB; simp [warpStep, hBg, hcB]
      | some c =>
        have hcA : i.control sA.warp = some c := by rw [hctl]; exact hcB
        cases c with
        | next => rw [warpStep_next hk hcA]; simp
        | stop => rw [warpStep_stop hk hcA]; simp
        | sync => rw [warpStep_sync hk hcA]; simp
        | jump t =>
          obtain ⟨a', hf⟩ := jumpOK_label hjump (control_jump_core i _ t hcA)
          rw [warpStep_jump hk hcA hf]; simp
    | dead d =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      rw [warpStep_next hk (control_plain _ _ (isMovImm_eff ar hc.1.1.1 sA).1)]; simp
    | copy d s =>
      rw [hkind] at hc
      simp only [Bool.and_eq_true] at hc
      rw [warpStep_next hk (control_plain _ _ (isCopy_eff ar hc.1.1.1.1 sA).1)]; simp
    | ldg =>
      rw [hkind] at hc
      cases hparts : ldgParts i with
      | none => rw [hparts] at hc; cases hc
      | some q =>
        obtain ⟨dst, addr⟩ := q
        have hi := ldgParts_eq hparts
        subst hi
        rw [warpStep_next hk (control_plain _ _ rfl)]; simp
    | cmma s =>
      rw [hkind] at hc
      cases hparts : mmaParts i with
      | none => rw [hparts] at hc; cases hc
      | some ops =>
        have hi := mmaParts_eq hparts
        subst hi
        rw [warpStep_next hk (control_plain _ _ rfl)]; simp

/-- kernel B simulates kernel A -/
def simB (ar : Arith) : FSim ar flashAttention prior where
  f := f
  R := fun a t s => Rs a t s ∧ Run ar a t
  f_mono := f_mono
  f_zero := rfl
  R_mem := fun _ _ _ h => ⟨h.1.eq.shared, h.1.eq.global⟩
  R_stable := by
    rintro _ _ _ sh gl ⟨h,_,r⟩;exact ⟨h.stable sh gl,_,.mem sh gl r⟩
  init := fun s => ⟨Rs.init s,0,.init⟩
  step := by
    intro a t s p u h hw
    have hh := sim_step ar a t s p u h.2 h.1 hw
    have he : ∀ q : Pos, ∀ x, warpStep ar flashAttention a t = some (q,x) →
        (q.status = .running → Run ar q.pc x) ∧ (q.status = .waiting → Run ar (a+1) x) := by
      intro q x hx
      obtain ⟨i,hk,ha⟩ := warpStep_cases hx
      rcases ha with ⟨_,rfl,rfl⟩|⟨hc,rfl,rfl⟩|⟨l,d,hc,hf,rfl,rfl⟩|⟨hc,rfl,rfl⟩
      · simp
      · have he := (FA.basic_control (FA.basic_get FA.aCheck hk) x.warp).1.mp hc
        subst i;exact ⟨by simp,fun _ => h.2.next hk (.inr hc)⟩
      · obtain ⟨_,r⟩ := h.2;exact ⟨fun _ => ⟨_,.jump r hk hc hf⟩,by simp⟩
      · exact ⟨fun _ => h.2.next hk (.inl hc),by simp⟩
    have hh' := he _ _ hw
    rcases hh with ⟨rfl,hf,hr⟩|⟨v,hv,hs,hg,hr⟩
    · exact .inl ⟨rfl,hf,hr,hh'.1 rfl⟩
    · refine .inr ⟨_,hv,hs,hg,?_⟩
      cases hp : p.status <;> rw [hp] at hr
      case running => exact ⟨hr,hh'.1 hp⟩
      case waiting => exact ⟨hr.1,hr.2,hh'.2 hp⟩
      case done => trivial
  prog := fun a t s h => prog_step ar a t s h.1

end OPT

theorem prior_equiv : Equivalent OPT.prior :=
  fun _ _ _ _ ar start => (OPT.simB ar).grid_equiv start
--- AGENT
