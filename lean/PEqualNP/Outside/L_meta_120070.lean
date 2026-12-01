import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333153 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [4, 9]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 13]⟩], 16⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
