import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120198 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362669 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
