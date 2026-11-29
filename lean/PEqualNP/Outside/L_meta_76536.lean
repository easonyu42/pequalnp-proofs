import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76536 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31521232823 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [14, 6]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [17, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [21, 12]⟩, ⟨.and, [24, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [20, 10]⟩, ⟨.or, [27, 26]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [30, 29]⟩, ⟨.or, [25, 31]⟩, ⟨.or, [28, 32]⟩], 33⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
