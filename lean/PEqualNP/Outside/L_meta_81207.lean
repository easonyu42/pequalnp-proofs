import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81207 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17680966037 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [12, 18]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [19, 16]⟩, ⟨.and, [10, 21]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [17, 25]⟩, ⟨.or, [24, 24]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [29, 27]⟩, ⟨.or, [28, 30]⟩], 31⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
