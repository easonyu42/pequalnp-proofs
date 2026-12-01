import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_119982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18130146 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [12]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 13]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
