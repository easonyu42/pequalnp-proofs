import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120088 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18394339 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
