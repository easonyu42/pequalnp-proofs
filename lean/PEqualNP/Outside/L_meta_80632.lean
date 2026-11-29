import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80632 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33886979597 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [14, 19]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [22, 5]⟩, ⟨.or, [20, 25]⟩, ⟨.or, [23, 21]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [28, 15]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [27, 26]⟩, ⟨.or, [30, 31]⟩], 32⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
