import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81221 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39836941511 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 7]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [20, 15]⟩, ⟨.and, [18, 5]⟩, ⟨.and, [19, 3]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [4, 25]⟩, ⟨.and, [26, 12]⟩, ⟨.or, [17, 22]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [29, 6]⟩, ⟨.or, [23, 30]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [21, 32]⟩, ⟨.or, [33, 31]⟩, ⟨.or, [27, 34]⟩], 35⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
