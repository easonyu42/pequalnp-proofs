import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76396 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16849328603 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [15, 1]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [11, 1]⟩, ⟨.or, [9, 18]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [5, 22]⟩, ⟨.or, [17, 16]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [23, 21]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [11, 22]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [28, 27]⟩, ⟨.or, [24, 29]⟩, ⟨.or, [31, 30]⟩, ⟨.or, [32, 33]⟩], 34⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
