import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120014 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193573 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
