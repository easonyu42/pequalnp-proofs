import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74513 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33139943 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [2, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [17, 13]⟩, ⟨.or, [18, 6]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
