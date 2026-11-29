import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80624 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29652374271 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 7]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [16, 0]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 1]⟩, ⟨.or, [18, 6]⟩, ⟨.and, [15, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [22, 17]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [19, 5]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [28, 21]⟩, ⟨.and, [27, 24]⟩, ⟨.or, [23, 29]⟩, ⟨.or, [31, 30]⟩], 32⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
