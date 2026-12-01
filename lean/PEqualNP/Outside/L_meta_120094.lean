import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120094 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397283 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [14, 2]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
