import Sumner_PureSites03

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g334 : Edges 15 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8), (14,0)]

theorem boundg334 : Universal (edge g334) 15 :=
  LeafCertificates.relabel g334 PortBatch.g86 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg86) (by decide)

noncomputable def site028385211v2 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,2,false,0,LeafCertificates.tail PortBatch.entry028385211.tree 2 false g334 15 0
    (by exact @PortBatch.case028385211) (by exact @boundg334) (by decide) {2,1,3,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g335 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8), (14,0)]

theorem boundg335 : Universal (edge g335) 24 :=
  LeafCertificates.relabel g335 PortBatch.g211 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg211) (by decide)

noncomputable def site028385211v3 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,3,true,8,LeafCertificates.tail PortBatch.entry028385211.tree 3 true g335 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg335) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385211v4 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,4,true,8,LeafCertificates.tail PortBatch.entry028385211.tree 4 true g335 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg335) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385211v5 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,5,true,8,LeafCertificates.tail PortBatch.entry028385211.tree 5 true g335 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg335) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385211v6 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,6,true,8,LeafCertificates.tail PortBatch.entry028385211.tree 6 true g335 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg335) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g336 : Edges 15 := [(0,1), (0,7), (2,1), (2,3), (2,4), (2,5), (2,6), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8), (14,0)]

noncomputable def middle35grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]).get

theorem middle35 : PortOrder.Middle (edge g336) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g336) middle35grade 24 9 13 {8}
    [(7,8,true,0), (11,8,false,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (12,8,false,0), (13,7,true,0), (14,0,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g336) (edge g13) middle35grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g337 : Edges 14 := [(0,1), (0,6), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

def g338 : Edges 10 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (6,3), (7,3), (9,0)]

theorem boundg338 : Universal (edge g338) 13 :=
  LeafCertificates.relabel g338 PortBatch.g97 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg97) (by decide)

theorem boundg337 : Universal (edge g337) 14 :=
  combine_pieces g337 g338 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @boundg338) (by exact @boundg6) (by decide) (by decide)

def g336p2 : Rule (edge g336) :=
  labelled_rule g336 g3 g337 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg337) (by decide) (by decide)

def g339 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (10,7), (11,7), (12,0)]

def g340 : Edges 5 := [(0,1), (0,2), (3,0), (4,0)]

theorem boundg340 : Universal (edge g340) 7 :=
  LeafCertificates.relabel g340 PortBatch.g90 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg90) (by decide)

theorem boundg339 : Universal (edge g339) 15 :=
  combine_pieces g339 g210 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    13 7 (by exact @boundg210) (by exact @boundg340) (by decide) (by decide)

def g336p7 : Rule (edge g336) :=
  labelled_rule g336 g339 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg339) (by exact @boundg13) (by decide) (by decide)

def g341 : Edges 14 := [(0,6), (1,2), (1,3), (1,4), (1,5), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7), (13,0)]

def g342 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (2,4), (5,2), (6,2), (8,0)]

theorem boundg342 : Universal (edge g342) 12 :=
  LeafCertificates.relabel g342 PortBatch.g101 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg101) (by decide)

theorem boundg341 : Universal (edge g341) 17 :=
  combine_pieces g341 g342 g216 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg342) (by exact @boundg216) (by decide) (by decide)

def g336p1 : Rule (edge g336) :=
  labelled_rule g336 g341 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @boundg341) (by exact @boundg3) (by decide) (by decide)

theorem boundg336 : Universal (edge g336) 24 :=
  ScoreSeed.by_scores ([g336p2, g336p7, g336p1] : List (Rule (edge g336))).get 24 9 13 (by decide) middle35

noncomputable def site028385211v7 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,7,true,8,LeafCertificates.tail PortBatch.entry028385211.tree 7 true g336 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg336) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g343 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,13), (9,8), (9,10), (11,9), (12,9), (14,0)]

def g344 : Edges 15 := [(0,14), (1,0), (1,2), (3,2), (4,2), (5,2), (6,2), (7,1), (8,0), (8,9), (9,11), (9,12), (10,9), (13,8)]

noncomputable def middle36grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle36 : PortOrder.Middle (edge g344) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g344) middle36grade 24 10 13 {9}
    [(8,9,false,0), (10,9,false,0), (0,8,true,0), (13,8,false,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (14,0,true,0), (7,1,false,0), (11,9,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g344) (edge g13) middle36grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g345 : Edges 14 := [(0,1), (0,7), (1,6), (7,12), (8,7), (8,9), (10,8), (11,8), (13,0)]

def g346 : Edges 10 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (6,4), (7,4), (9,0)]

def g347 : Edges 8 := [(0,1), (2,7), (3,2), (3,4), (5,3), (6,3)]

def g348 : Edges 6 := [(0,5), (1,0), (1,2), (3,1), (4,1)]

theorem boundg348 : Universal (edge g348) 7 :=
  LeafCertificates.relabel g348 PortBatch.g116 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg116) (by decide)

theorem boundg347 : Universal (edge g347) 8 :=
  combine_pieces g347 g348 g38 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 2 (by exact @boundg348) (by exact @boundg38) (by decide) (by decide)

def g346p0 : Rule (edge g346) :=
  labelled_rule g346 g13 g347 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg347) (by decide) (by decide)

def g349 : Edges 7 := [(0,1), (0,3), (1,2), (3,5), (6,0)]

theorem boundg349 : Universal (edge g349) 7 :=
  LeafCertificates.relabel g349 PortPilot.g84 ([0, 1, 3, 4, 2, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg84) (by decide)

def g346p4 : Rule (edge g346) :=
  labelled_rule g346 g24 g349 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @boundg24) (by exact @boundg349) (by decide) (by decide)

def g350 : Edges 9 := [(0,1), (0,3), (1,2), (3,7), (4,3), (4,5), (6,4), (8,0)]

theorem boundg350 : Universal (edge g350) 12 :=
  LeafCertificates.relabel g350 PortPilot.g66 ([0, 6, 7, 1, 2, 3, 4, 5, 8]).get false (by decide) (by decide) (by exact @PortPilot.boundg66) (by decide)

def g346p6 : Rule (edge g346) :=
  labelled_rule g346 g3 g350 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg350) (by decide) (by decide)

theorem boundg346 : Universal (edge g346) 14 :=
  by_window ([g346p0, g346p4, g346p6] : List (Rule (edge g346))).get 14 0 7 (by decide) (by decide)

theorem boundg345 : Universal (edge g345) 14 :=
  combine_pieces g345 g346 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg346) (by exact @boundg6) (by decide) (by decide)

def g343p2 : Rule (edge g343) :=
  labelled_rule g343 g3 g345 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg345) (by decide) (by decide)

def g351 : Edges 13 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,9), (10,8), (11,8), (12,0)]

def g352 : Edges 4 := [(0,1), (2,0), (3,0)]

theorem boundg352 : Universal (edge g352) 5 :=
  LeafCertificates.relabel g352 g222 ([0, 3, 1, 2]).get true (by decide) (by decide) (by exact @boundg222) (by decide)

theorem boundg351 : Universal (edge g351) 14 :=
  combine_pieces g351 g221 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 5 (by exact @boundg221) (by exact @boundg352) (by decide) (by decide)

def g343p8 : Rule (edge g343) :=
  labelled_rule g343 g351 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    14 1 (by exact @boundg351) (by exact @boundg13) (by decide) (by decide)

def g353 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,12), (8,7), (8,9), (10,8), (11,8), (13,0)]

def g354 : Edges 14 := [(0,13), (1,0), (1,2), (3,2), (4,2), (5,2), (6,1), (7,0), (7,8), (8,10), (8,11), (9,8), (12,7)]

noncomputable def middle37grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]).get

theorem middle37 : PortOrder.Middle (edge g354) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g354) middle37grade 22 9 12 {8}
    [(7,8,false,0), (9,8,false,0), (0,7,true,0), (12,7,false,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,0,true,0), (6,1,false,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g354) (edge g13) middle37grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g355 : Edges 12 := [(0,5), (1,0), (1,2), (1,3), (1,4), (6,11), (7,6), (7,8), (9,7), (10,7)]

theorem boundg355 : Universal (edge g355) 13 :=
  combine_pieces g355 g262 g348 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 7 (by exact @boundg262) (by exact @boundg348) (by decide) (by decide)

def g353p0 : Rule (edge g353) :=
  labelled_rule g353 g13 g355 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 13 (by exact @boundg13) (by exact @boundg355) (by decide) (by decide)

def g356 : Edges 12 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (9,7), (10,7), (11,0)]

theorem boundg356 : Universal (edge g356) 13 :=
  combine_pieces g356 g226 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7]).get
    11 5 (by exact @boundg226) (by exact @boundg352) (by decide) (by decide)

def g353p7 : Rule (edge g353) :=
  labelled_rule g353 g356 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    13 1 (by exact @boundg356) (by exact @boundg13) (by decide) (by decide)

def g357 : Edges 13 := [(0,1), (0,6), (1,5), (6,11), (7,6), (7,8), (9,7), (10,7), (12,0)]

theorem boundg357 : Universal (edge g357) 14 :=
  combine_pieces g357 g346 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg346) (by exact @boundg26) (by decide) (by decide)

def g353p2 : Rule (edge g353) :=
  labelled_rule g353 g3 g357 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg3) (by exact @boundg357) (by decide) (by decide)

def g358 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,11), (7,6), (7,8), (9,7), (10,7), (12,0)]

def g359 : Edges 13 := [(0,12), (1,0), (1,2), (3,2), (4,2), (5,1), (6,0), (6,7), (7,9), (7,10), (8,7), (11,6)]

noncomputable def middle38grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0]).get

theorem middle38 : PortOrder.Middle (edge g359) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g359) middle38grade 20 8 11 {7}
    [(6,7,false,0), (8,7,false,0), (0,6,true,0), (11,6,false,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (12,0,true,0), (5,1,false,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g359) (edge g13) middle38grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g360 : Edges 11 := [(0,4), (1,0), (1,2), (1,3), (5,10), (6,5), (6,7), (8,6), (9,6)]

theorem boundg360 : Universal (edge g360) 12 :=
  combine_pieces g360 g314 g348 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    7 7 (by exact @boundg314) (by exact @boundg348) (by decide) (by decide)

def g358p0 : Rule (edge g358) :=
  labelled_rule g358 g13 g360 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 12 (by exact @boundg13) (by exact @boundg360) (by decide) (by decide)

def g361 : Edges 11 := [(0,4), (1,2), (1,3), (4,9), (5,4), (5,6), (7,5), (8,5), (10,0)]

def g362 : Edges 8 := [(0,1), (1,6), (2,1), (2,3), (4,2), (5,2), (7,0)]

theorem boundg362 : Universal (edge g362) 10 :=
  LeafCertificates.relabel g362 PortBatch.g307 ([2, 1, 0, 5, 6, 7, 4, 3]).get false (by decide) (by decide) (by exact @PortBatch.boundg307) (by decide)

theorem boundg361 : Universal (edge g361) 12 :=
  combine_pieces g361 g362 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg362) (by exact @boundg52) (by decide) (by decide)

def g358p1 : Rule (edge g358) :=
  labelled_rule g358 g361 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg361) (by exact @boundg13) (by decide) (by decide)

def g363 : Edges 12 := [(0,1), (0,5), (1,4), (5,10), (6,5), (6,7), (8,6), (9,6), (11,0)]

theorem boundg363 : Universal (edge g363) 14 :=
  combine_pieces g363 g346 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg346) (by exact @boundg24) (by decide) (by decide)

def g358p2 : Rule (edge g358) :=
  labelled_rule g358 g3 g363 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg363) (by decide) (by decide)

def g364 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,10), (6,5), (6,7), (8,6), (9,6), (11,0)]

noncomputable def middle39grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

theorem middle39 : PortOrder.Middle (edge g364) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g364) middle39grade 18 8 9 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (0,5,false,0), (10,5,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,0,false,0), (4,1,true,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g364) (edge g13) middle39grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g365 : Edges 10 := [(0,3), (1,0), (1,2), (4,9), (5,4), (5,6), (7,5), (8,5)]

theorem boundg365 : Universal (edge g365) 10 :=
  combine_pieces g365 g348 g235 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg348) (by exact @boundg235) (by decide) (by decide)

def g364p0 : Rule (edge g364) :=
  labelled_rule g364 g13 g365 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg365) (by decide) (by decide)

def g366 : Edges 10 := [(0,3), (1,2), (3,8), (4,3), (4,5), (6,4), (7,4), (9,0)]

theorem boundg366 : Universal (edge g366) 10 :=
  combine_pieces g366 g362 g38 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg362) (by exact @boundg38) (by decide) (by decide)

def g364p1 : Rule (edge g364) :=
  labelled_rule g364 g366 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 1 (by exact @boundg366) (by exact @boundg13) (by decide) (by decide)

def g367 : Edges 11 := [(0,1), (0,4), (1,3), (4,9), (5,4), (5,6), (7,5), (8,5), (10,0)]

theorem boundg367 : Universal (edge g367) 14 :=
  combine_pieces g367 g346 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg346) (by exact @boundg13) (by decide) (by decide)

def g364p2 : Rule (edge g364) :=
  labelled_rule g364 g3 g367 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg367) (by decide) (by decide)

def g368 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,9), (5,4), (5,6), (7,5), (8,5), (10,0)]

def g369 : Edges 9 := [(0,2), (1,0), (3,8), (4,3), (4,5), (6,4), (7,4)]

theorem boundg369 : Universal (edge g369) 9 :=
  combine_pieces g369 g348 g240 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 3 (by exact @boundg348) (by exact @boundg240) (by decide) (by decide)

def g368p0 : Rule (edge g368) :=
  labelled_rule g368 g13 g369 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg369) (by decide) (by decide)

def g368p2 : Rule (edge g368) :=
  labelled_rule g368 g3 g346 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg346) (by decide) (by decide)

def g370 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (4,6), (7,0)]

theorem boundg370 : Universal (edge g370) 8 :=
  LeafCertificates.relabel g370 PortBatch.g160 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg160) (by decide)

def g368p5 : Rule (edge g368) :=
  labelled_rule g368 g24 g370 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg24) (by exact @boundg370) (by decide) (by decide)

theorem boundg368 : Universal (edge g368) 16 :=
  by_window ([g368p0, g368p2, g368p5] : List (Rule (edge g368))).get 16 0 8 (by decide) (by decide)

def g364p3 : Rule (edge g364) :=
  labelled_rule g364 g368 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg368) (by exact @boundg3) (by decide) (by decide)

theorem boundg364 : Universal (edge g364) 18 :=
  ScoreSeed.by_scores ([g364p0, g364p1, g364p2, g364p3] : List (Rule (edge g364))).get 18 8 9 (by decide) middle39

def g358p3 : Rule (edge g358) :=
  labelled_rule g358 g364 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg364) (by exact @boundg3) (by decide) (by decide)

theorem boundg358 : Universal (edge g358) 20 :=
  ScoreSeed.by_scores ([g358p0, g358p1, g358p2, g358p3] : List (Rule (edge g358))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge g358) (E:=edge g359) (by decide) middle38 (by decide))

def g353p3 : Rule (edge g353) :=
  labelled_rule g353 g358 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg358) (by exact @boundg3) (by decide) (by decide)

theorem boundg353 : Universal (edge g353) 22 :=
  ScoreSeed.by_scores ([g353p0, g353p7, g353p2, g353p3] : List (Rule (edge g353))).get 22 9 12 (by decide) (PortOrder.turn_middle (D:=edge g353) (E:=edge g354) (by decide) middle37 (by decide))

def g343p3 : Rule (edge g343) :=
  labelled_rule g343 g353 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg353) (by exact @boundg3) (by decide) (by decide)

theorem boundg343 : Universal (edge g343) 24 :=
  ScoreSeed.by_scores ([g343p2, g343p8, g343p3] : List (Rule (edge g343))).get 24 10 13 (by decide) (PortOrder.turn_middle (D:=edge g343) (E:=edge g344) (by decide) middle36 (by decide))

noncomputable def site028385211v10 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,10,true,8,LeafCertificates.tail PortBatch.entry028385211.tree 10 true g343 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg343) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385211v11 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,11,true,8,LeafCertificates.tail PortBatch.entry028385211.tree 11 true g343 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg343) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385211v12 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,12,false,8,LeafCertificates.tail PortBatch.entry028385211.tree 12 false g217 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg217) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385211v13 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,13,false,8,LeafCertificates.tail PortBatch.entry028385211.tree 13 false g217 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg217) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g371 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (9,8), (9,10), (9,11), (12,9), (13,9), (14,0)]

noncomputable def middle40grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle40 : PortOrder.Middle (edge g371) 24 8 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g371) middle40grade 24 8 13 {9}
    [(8,9,true,0), (0,8,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (12,9,false,0), (7,1,true,0), (13,9,false,0), (14,0,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g371) (edge g13) middle40grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g372 : Edges 14 := [(0,1), (0,7), (1,6), (8,7), (8,9), (8,10), (11,8), (12,8), (13,0)]

def g373 : Edges 10 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (7,4), (8,4), (9,0)]

theorem boundg373 : Universal (edge g373) 13 :=
  LeafCertificates.relabel g373 PortBatch.g411 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg411) (by decide)

theorem boundg372 : Universal (edge g372) 14 :=
  combine_pieces g372 g373 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @boundg373) (by exact @boundg6) (by decide) (by decide)

def g371p2 : Rule (edge g371) :=
  labelled_rule g371 g3 g372 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg372) (by decide) (by decide)

def g374 : Edges 14 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,9), (8,10), (11,8), (12,8), (13,0)]

theorem boundg374 : Universal (edge g374) 16 :=
  combine_pieces g374 g221 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    14 7 (by exact @boundg221) (by exact @boundg340) (by decide) (by decide)

def g371p8 : Rule (edge g371) :=
  labelled_rule g371 g374 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg374) (by exact @boundg3) (by decide) (by decide)

theorem boundg371 : Universal (edge g371) 24 :=
  ScoreSeed.by_scores ([g371p2, g371p8] : List (Rule (edge g371))).get 24 8 13 (by decide) middle40

noncomputable def site028385211v14 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,14,true,8,LeafCertificates.tail PortBatch.entry028385211.tree 14 true g371 24 8
    (by exact @PortBatch.case028385211) (by exact @boundg371) (by decide) {14,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g375 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (12,9), (13,9)]

noncomputable def middle41grade : Fin 15 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle41 : PortOrder.Middle (edge g375) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g375) middle41grade 25 10 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (7,1,true,0), (14,8,true,0), (12,9,false,0), (13,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g375) (edge g13) middle41grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g376 : Edges 14 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8)]

def g377 : Edges 10 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4)]

theorem boundg377 : Universal (edge g377) 13 :=
  LeafCertificates.relabel g377 PortBatch.g106 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg106) (by decide)

theorem boundg376 : Universal (edge g376) 14 :=
  combine_pieces g376 g377 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 4 (by exact @boundg377) (by exact @boundg6) (by decide) (by decide)

def g375p2 : Rule (edge g375) :=
  labelled_rule g375 g3 g376 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg376) (by decide) (by decide)

def g378 : Edges 13 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,9), (8,10), (11,8), (12,8)]

theorem boundg378 : Universal (edge g378) 15 :=
  combine_pieces g378 g299 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    13 7 (by exact @boundg299) (by exact @boundg340) (by decide) (by decide)

def g375p8 : Rule (edge g375) :=
  labelled_rule g375 g378 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0)]).get
    15 1 (by exact @boundg378) (by exact @boundg13) (by decide) (by decide)

def g379 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (11,8), (12,8)]

noncomputable def middle42grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]).get

theorem middle42 : PortOrder.Middle (edge g379) 23 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g379) middle42grade 23 9 12 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,7,true,0), (6,1,true,0), (11,8,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g379) (edge g13) middle42grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g380 : Edges 13 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7)]

theorem boundg380 : Universal (edge g380) 13 :=
  combine_pieces g380 g377 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 3 (by exact @boundg377) (by exact @boundg26) (by decide) (by decide)

def g379p2 : Rule (edge g379) :=
  labelled_rule g379 g3 g380 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg3) (by exact @boundg380) (by decide) (by decide)

def g381 : Edges 12 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6)]

def g382 : Edges 8 := [(0,1), (1,7), (2,1), (2,3), (2,4), (5,2), (6,2)]

def g383 : Edges 5 := [(0,1), (1,4)]

theorem boundg383 : Universal (edge g383) 5 :=
  LeafCertificates.relabel g383 PortBatch.g393 ([4, 0, 2, 3, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg393) (by decide)

def g382p2 : Rule (edge g382) :=
  labelled_rule g382 g24 g383 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4)]).get
    2 5 (by exact @boundg24) (by exact @boundg383) (by decide) (by decide)

def g382p5 : Rule (edge g382) :=
  labelled_rule g382 g3 g296 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg3) (by exact @boundg296) (by decide) (by decide)

theorem boundg382 : Universal (edge g382) 11 :=
  by_window ([g382p2, g382p5] : List (Rule (edge g382))).get 11 0 5 (by decide) (by decide)

theorem boundg381 : Universal (edge g381) 14 :=
  combine_pieces g381 g382 g253 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg382) (by exact @boundg253) (by decide) (by decide)

def g379p1 : Rule (edge g379) :=
  labelled_rule g379 g381 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg381) (by exact @boundg13) (by decide) (by decide)

def g384 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (10,7), (11,7)]

noncomputable def middle43grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0]).get

theorem middle43 : PortOrder.Middle (edge g384) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g384) middle43grade 20 8 10 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (10,7,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g384) (edge g13) middle43grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g385 : Edges 11 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5)]

theorem boundg385 : Universal (edge g385) 12 :=
  combine_pieces g385 g382 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg382) (by exact @boundg52) (by decide) (by decide)

def g384p1 : Rule (edge g384) :=
  labelled_rule g384 g385 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg385) (by exact @boundg13) (by decide) (by decide)

def g386 : Edges 12 := [(0,1), (0,5), (1,4), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6)]

theorem boundg386 : Universal (edge g386) 13 :=
  combine_pieces g386 g377 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg377) (by exact @boundg24) (by decide) (by decide)

def g384p2 : Rule (edge g384) :=
  labelled_rule g384 g3 g386 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg3) (by exact @boundg386) (by decide) (by decide)

def g387 : Edges 10 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,9)]

theorem boundg387 : Universal (edge g387) 11 :=
  combine_pieces g387 g305 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    11 2 (by exact @boundg305) (by exact @boundg24) (by decide) (by decide)

def g384p7 : Rule (edge g384) :=
  labelled_rule g384 g24 g387 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9)]).get
    2 11 (by exact @boundg24) (by exact @boundg387) (by decide) (by decide)

def g388 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (9,6), (10,6)]

noncomputable def middle44grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0]).get

theorem middle44 : PortOrder.Middle (edge g388) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g388) middle44grade 17 7 8 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (4,1,true,0), (9,6,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g388) (edge g13) middle44grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g389 : Edges 11 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5)]

theorem boundg389 : Universal (edge g389) 11 :=
  LeafCertificates.relabel g389 PortBatch.g203 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg203) (by decide)

def g388p0 : Rule (edge g388) :=
  labelled_rule g388 g3 g389 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg389) (by decide) (by decide)

def g390 : Edges 10 := [(0,1), (1,4), (2,1), (2,3), (5,6), (5,7), (8,5), (9,5)]

theorem boundg390 : Universal (edge g390) 10 :=
  combine_pieces g390 g340 g318 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 5 (by exact @boundg340) (by exact @boundg318) (by decide) (by decide)

def g388p5 : Rule (edge g388) :=
  labelled_rule g388 g390 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    10 1 (by exact @boundg390) (by exact @boundg13) (by decide) (by decide)

def g391 : Edges 9 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,8)]

theorem boundg391 : Universal (edge g391) 9 :=
  combine_pieces g391 g308 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @boundg308) (by exact @boundg24) (by decide) (by decide)

def g388p6 : Rule (edge g388) :=
  labelled_rule g388 g24 g391 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inr (.inl 8)]).get
    2 9 (by exact @boundg24) (by exact @boundg391) (by decide) (by decide)

def g392 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (8,5), (9,5)]

noncomputable def middle45grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle45 : PortOrder.Middle (edge g392) 15 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g392) middle45grade 15 5 7 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (1,0,true,0), (3,1,true,0), (10,4,true,0), (2,1,false,0), (8,5,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g392) (edge g13) middle45grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g393 : Edges 10 := [(0,2), (1,0), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4)]

theorem boundg393 : Universal (edge g393) 10 :=
  LeafCertificates.relabel g393 PortBatch.g181 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg181) (by decide)

def g392p0 : Rule (edge g392) :=
  labelled_rule g392 g3 g393 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg393) (by decide) (by decide)

def g394 : Edges 9 := [(0,1), (1,3), (2,1), (4,5), (4,6), (7,4), (8,4)]

def g395 : Edges 4 := [(0,1), (1,3), (2,1)]

theorem boundg395 : Universal (edge g395) 5 :=
  LeafCertificates.relabel g395 g352 ([2, 0, 3, 1]).get false (by decide) (by decide) (by exact @boundg352) (by decide)

theorem boundg394 : Universal (edge g394) 10 :=
  combine_pieces g394 g340 g395 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 5 (by exact @boundg340) (by exact @boundg395) (by decide) (by decide)

def g392p4 : Rule (edge g392) :=
  labelled_rule g392 g394 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0)]).get
    10 1 (by exact @boundg394) (by exact @boundg13) (by decide) (by decide)

def g396 : Edges 8 := [(0,1), (0,4), (1,3), (2,1), (4,7)]

theorem boundg396 : Universal (edge g396) 8 :=
  LeafCertificates.relabel g396 PortBatch.g428 ([1, 0, 4, 7, 2, 5, 6, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg428) (by decide)

def g392p5 : Rule (edge g392) :=
  labelled_rule g392 g24 g396 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 8 (by exact @boundg24) (by exact @boundg396) (by decide) (by decide)

def g397 : Edges 10 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (7,4), (8,4)]

def g398 : Edges 7 := [(0,1), (0,3), (2,1), (3,6)]

theorem boundg398 : Universal (edge g398) 7 :=
  combine_pieces g398 g325 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4]).get
    5 2 (by exact @boundg325) (by exact @boundg24) (by decide) (by decide)

def g397p4 : Rule (edge g397) :=
  labelled_rule g397 g24 g398 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6)]).get
    2 7 (by exact @boundg24) (by exact @boundg398) (by decide) (by decide)

def g399 : Edges 9 := [(1,0), (2,8), (3,2), (3,4), (3,5), (6,3), (7,3)]

theorem boundg399 : Universal (edge g399) 10 :=
  LeafCertificates.relabel g399 PortBatch.g92 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg92) (by decide)

def g397p0 : Rule (edge g397) :=
  labelled_rule g397 g3 g399 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg3) (by exact @boundg399) (by decide) (by decide)

theorem boundg397 : Universal (edge g397) 14 :=
  by_window ([g397p4, g397p0] : List (Rule (edge g397))).get 14 0 7 (by decide) (by decide)

def g392p3 : Rule (edge g392) :=
  labelled_rule g392 g397 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg397) (by exact @boundg3) (by decide) (by decide)

theorem boundg392 : Universal (edge g392) 15 :=
  ScoreSeed.by_scores ([g392p0, g392p4, g392p5, g392p3] : List (Rule (edge g392))).get 15 5 7 (by decide) middle45

def g388p3 : Rule (edge g388) :=
  labelled_rule g388 g392 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg392) (by exact @boundg3) (by decide) (by decide)

theorem boundg388 : Universal (edge g388) 17 :=
  ScoreSeed.by_scores ([g388p0, g388p5, g388p6, g388p3] : List (Rule (edge g388))).get 17 7 8 (by decide) middle44

def g384p3 : Rule (edge g384) :=
  labelled_rule g384 g388 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg388) (by exact @boundg3) (by decide) (by decide)

theorem boundg384 : Universal (edge g384) 20 :=
  ScoreSeed.by_scores ([g384p1, g384p2, g384p7, g384p3] : List (Rule (edge g384))).get 20 8 10 (by decide) middle43

def g379p3 : Rule (edge g379) :=
  labelled_rule g379 g384 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg384) (by exact @boundg3) (by decide) (by decide)

theorem boundg379 : Universal (edge g379) 23 :=
  ScoreSeed.by_scores ([g379p2, g379p1, g379p3] : List (Rule (edge g379))).get 23 9 12 (by decide) middle42

def g375p3 : Rule (edge g375) :=
  labelled_rule g375 g379 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 0 (by exact @boundg379) (by exact @boundg3) (by decide) (by decide)

theorem boundg375 : Universal (edge g375) 25 :=
  ScoreSeed.by_scores ([g375p2, g375p8, g375p3] : List (Rule (edge g375))).get 25 10 13 (by decide) middle41

noncomputable def site028385211v15 : LeafCertificates.Entry :=
  ⟨"c16-028385211",PortBatch.entry028385211.tree,15,false,9,LeafCertificates.tail PortBatch.entry028385211.tree 15 false g375 25 9
    (by exact @PortBatch.case028385211) (by exact @boundg375) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
