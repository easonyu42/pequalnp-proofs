import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397635 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [15, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
