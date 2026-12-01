import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120220 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20425959 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 4]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [14]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
