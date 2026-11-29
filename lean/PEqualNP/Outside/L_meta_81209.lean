import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81209 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43331472157 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [5, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [15, 4]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [19, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 21]⟩, ⟨.or, [18, 12]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [27, 23]⟩, ⟨.and, [0, 26]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [30, 25]⟩], 31⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
