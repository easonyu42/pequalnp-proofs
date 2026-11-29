import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76544 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58914823484 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [2, 9]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [14, 3]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.and, [22, 11]⟩, ⟨.and, [22, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [25, 23]⟩, ⟨.or, [8, 24]⟩, ⟨.or, [27, 26]⟩, ⟨.or, [28, 29]⟩], 30⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
