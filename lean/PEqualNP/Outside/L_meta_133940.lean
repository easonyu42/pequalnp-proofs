import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_133940 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497895 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [6, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [13, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
