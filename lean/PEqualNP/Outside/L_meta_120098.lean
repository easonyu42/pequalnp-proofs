import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397633 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
