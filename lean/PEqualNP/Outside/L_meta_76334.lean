import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76334 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60960481413 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [16, 5]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [15, 19]⟩, ⟨.and, [20, 14]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [22, 25]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [24, 27]⟩], 28⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
