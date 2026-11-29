import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81176 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11484298330 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [18, 8]⟩, ⟨.and, [20, 19]⟩, ⟨.and, [21, 10]⟩, ⟨.and, [22, 4]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [23, 23]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
