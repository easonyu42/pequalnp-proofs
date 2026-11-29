import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81191 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24793406712 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [14, 11]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [5, 15]⟩, ⟨.and, [20, 19]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [17, 23]⟩, ⟨.or, [18, 16]⟩, ⟨.or, [22, 26]⟩, ⟨.or, [21, 24]⟩, ⟨.or, [25, 28]⟩, ⟨.or, [29, 27]⟩], 30⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
