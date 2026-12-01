import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120118 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398503 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [11, 2]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 5]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
