import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81108 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7587890868 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 7]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [14, 22]⟩, ⟨.or, [23, 21]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [11, 25]⟩, ⟨.or, [26, 24]⟩], 27⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
