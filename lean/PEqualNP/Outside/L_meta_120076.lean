import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120076 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366945 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [13, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
