import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81225 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20793989473 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [5, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [15, 0]⟩, ⟨.and, [11, 20]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [13, 18]⟩, ⟨.or, [16, 23]⟩, ⟨.and, [22, 4]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [12, 26]⟩, ⟨.and, [20, 6]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [27, 30]⟩, ⟨.or, [31, 29]⟩], 32⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
