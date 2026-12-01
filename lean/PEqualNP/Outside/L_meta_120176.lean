import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120176 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352099 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [7, 3]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
