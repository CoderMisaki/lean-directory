import ProtectedTransfer

open LeanSVM

namespace B006

private theorem or_add_of_lt {x y i : Nat} (hx : x < 2 ^ i) :
    x ||| y * 2 ^ i = x + y * 2 ^ i := by
  rw [Nat.or_comm, Nat.mul_comm y (2 ^ i), ← Nat.two_pow_add_eq_or_of_lt hx,
    Nat.mul_comm (2 ^ i) y, Nat.add_comm]

private theorem readU32_toNat (s : SvmState) (a : UInt64) :
    (s.readU32 a).toNat =
      (s.readU8 a).toNat + (s.readU8 (a + 1)).toNat * 256 +
        (s.readU8 (a + 2)).toNat * 65536 + (s.readU8 (a + 3)).toNat * 16777216 := by
  have h0 : (s.mem a).toNat < 256 := (s.mem a).toNat_lt
  have h1 : (s.mem (a + 1)).toNat < 256 := (s.mem (a + 1)).toNat_lt
  have h2 : (s.mem (a + 2)).toNat < 256 := (s.mem (a + 2)).toNat_lt
  have h3 : (s.mem (a + 3)).toNat < 256 := (s.mem (a + 3)).toNat_lt
  unfold SvmState.readU32 SvmState.readU8
  simp only [UInt32.toNat_or, UInt8.toNat_toUInt32, UInt32.toNat_shiftLeft,
    show (8 : UInt32).toNat = 8 from rfl, show (16 : UInt32).toNat = 16 from rfl,
    show (24 : UInt32).toNat = 24 from rfl, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : (s.mem (a + 1)).toNat * 2 ^ 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : (s.mem (a + 2)).toNat * 2 ^ 16 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : (s.mem (a + 3)).toNat * 2 ^ 24 < 2 ^ 32)]
  rw [or_add_of_lt (i := 8) (by omega : (s.mem a).toNat < 2 ^ 8)]
  rw [or_add_of_lt (i := 16)
    (by omega : (s.mem a).toNat + (s.mem (a + 1)).toNat * 2 ^ 8 < 2 ^ 16)]
  rw [or_add_of_lt (i := 24)
    (by omega : (s.mem a).toNat + (s.mem (a + 1)).toNat * 2 ^ 8 +
      (s.mem (a + 2)).toNat * 2 ^ 16 < 2 ^ 24)]

private theorem readU32_bytes {s : SvmState} {a b : UInt64}
    (h : s.readU32 a = s.readU32 b) :
    ∀ k : UInt64, k < 4 → s.readU8 (a + k) = s.readU8 (b + k) := by
  have hnat : (s.readU32 a).toNat = (s.readU32 b).toNat := by rw [h]
  rw [readU32_toNat, readU32_toNat] at hnat
  have ha0 : (s.readU8 a).toNat < 256 := (s.readU8 a).toNat_lt
  have ha1 : (s.readU8 (a + 1)).toNat < 256 := (s.readU8 (a + 1)).toNat_lt
  have ha2 : (s.readU8 (a + 2)).toNat < 256 := (s.readU8 (a + 2)).toNat_lt
  have ha3 : (s.readU8 (a + 3)).toNat < 256 := (s.readU8 (a + 3)).toNat_lt
  have hb0 : (s.readU8 b).toNat < 256 := (s.readU8 b).toNat_lt
  have hb1 : (s.readU8 (b + 1)).toNat < 256 := (s.readU8 (b + 1)).toNat_lt
  have hb2 : (s.readU8 (b + 2)).toNat < 256 := (s.readU8 (b + 2)).toNat_lt
  have hb3 : (s.readU8 (b + 3)).toNat < 256 := (s.readU8 (b + 3)).toNat_lt
  have e0 : (s.readU8 a).toNat = (s.readU8 b).toNat := by omega
  have e1 : (s.readU8 (a + 1)).toNat = (s.readU8 (b + 1)).toNat := by omega
  have e2 : (s.readU8 (a + 2)).toNat = (s.readU8 (b + 2)).toNat := by omega
  have e3 : (s.readU8 (a + 3)).toNat = (s.readU8 (b + 3)).toNat := by omega
  intro k hk
  have hkn : k.toNat < 4 := by
    have := UInt64.lt_iff_toNat_lt.mp hk
    simpa using this
  have hcases : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
  rcases hcases with hc | hc | hc | hc
  · have hk0 : k = 0 := UInt64.toNat_inj.mp (by rw [hc]; rfl)
    subst hk0
    simp only [UInt64.add_zero]
    exact UInt8.toNat_inj.mp e0
  · have hk1 : k = 1 := UInt64.toNat_inj.mp (by rw [hc]; rfl)
    subst hk1
    exact UInt8.toNat_inj.mp e1
  · have hk2 : k = 2 := UInt64.toNat_inj.mp (by rw [hc]; rfl)
    subst hk2
    exact UInt8.toNat_inj.mp e2
  · have hk3 : k = 3 := UInt64.toNat_inj.mp (by rw [hc]; rfl)
    subst hk3
    exact UInt8.toNat_inj.mp e3

private theorem readU64_toNat (s : SvmState) (a : UInt64) :
    (s.readU64 a).toNat =
      (s.readU32 a).toNat + (s.readU32 (a + 4)).toNat * 4294967296 := by
  have hhi : (s.readU32 (a + 4)).toNat < 2 ^ 32 := (s.readU32 (a + 4)).toNat_lt
  have hlo : (s.readU32 a).toNat < 2 ^ 32 := (s.readU32 a).toNat_lt
  unfold SvmState.readU64
  simp only [UInt64.toNat_or, UInt32.toNat_toUInt64, UInt64.toNat_shiftLeft,
    show (32 : UInt64).toNat = 32 from rfl, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : (s.readU32 (a + 4)).toNat * 2 ^ 32 < 2 ^ 64)]
  rw [or_add_of_lt (i := 32) (by omega : (s.readU32 a).toNat < 2 ^ 32)]

private theorem addr_split {p k c : UInt64} (h : c.toNat ≤ k.toNat) :
    p + k = (p + c) + (k - c) := by
  rw [UInt64.add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _
    (UInt64.le_iff_toNat_le.mpr h)]
  have hk : k.toNat < 2 ^ 64 := k.toNat_lt
  have hc : c.toNat < 2 ^ 64 := c.toNat_lt
  omega

private theorem sub_lt_of_lt {k c n : UInt64} (hc : c.toNat ≤ k.toNat)
    (h : k.toNat < c.toNat + n.toNat) : k - c < n := by
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hc)]
  omega

private theorem readU64_bytes {s : SvmState} {a b : UInt64}
    (h : s.readU64 a = s.readU64 b) :
    ∀ k : UInt64, k < 8 → s.readU8 (a + k) = s.readU8 (b + k) := by
  have hnat : (s.readU64 a).toNat = (s.readU64 b).toNat := by rw [h]
  rw [readU64_toNat, readU64_toNat] at hnat
  have ha0 : (s.readU32 a).toNat < 2 ^ 32 := (s.readU32 a).toNat_lt
  have ha1 : (s.readU32 (a + 4)).toNat < 2 ^ 32 := (s.readU32 (a + 4)).toNat_lt
  have hb0 : (s.readU32 b).toNat < 2 ^ 32 := (s.readU32 b).toNat_lt
  have hb1 : (s.readU32 (b + 4)).toNat < 2 ^ 32 := (s.readU32 (b + 4)).toNat_lt
  have elo : (s.readU32 a).toNat = (s.readU32 b).toNat := by omega
  have ehi : (s.readU32 (a + 4)).toNat = (s.readU32 (b + 4)).toNat := by omega
  have hlo : s.readU32 a = s.readU32 b := UInt32.toNat_inj.mp elo
  have hhi : s.readU32 (a + 4) = s.readU32 (b + 4) := UInt32.toNat_inj.mp ehi
  intro k hk
  have hkn : k.toNat < 8 := by
    have := UInt64.lt_iff_toNat_lt.mp hk
    simpa using this
  by_cases hk4 : k.toNat < 4
  · exact readU32_bytes hlo k (UInt64.lt_iff_toNat_lt.mpr (by simpa using hk4))
  · have hc : (4 : UInt64).toNat ≤ k.toNat := by show 4 ≤ k.toNat; omega
    rw [addr_split hc, addr_split hc]
    exact readU32_bytes hhi (k - 4)
      (sub_lt_of_lt hc (by show k.toNat < 4 + 4; omega))

private theorem rawLoadU8_spec {p : Ptr} {s s' : SvmState} {b : UInt8}
    (h : rawLoadU8 p s = .ok b s') : b = s.readU8 p ∧ s = s' := by
  unfold rawLoadU8 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem rawLoadU64_spec {p : Ptr} {s s' : SvmState} {b : UInt64}
    (h : rawLoadU64 p s = .ok b s') : b = s.readU64 p ∧ s = s' := by
  unfold rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem pubkeyEq_spec {p1 p2 : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p1 p2 s = .ok b s') :
    s = s' ∧ (b = true → ∀ k : UInt64, k < 32 →
      s.readU8 (p1 + k) = s.readU8 (p2 + k)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s1, h1, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU64_spec h1
  obtain ⟨b0, s2, h2, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU64_spec h2
  by_cases he0 : s.readU64 p1 = s.readU64 p2
  · simp only [he0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a1, s3, h3, h⟩ := ProtectedTransfer.Verify.bind_ok h
    obtain ⟨rfl, rfl⟩ := rawLoadU64_spec h3
    obtain ⟨b1, s4, h4, h⟩ := ProtectedTransfer.Verify.bind_ok h
    obtain ⟨rfl, rfl⟩ := rawLoadU64_spec h4
    by_cases he1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)
    · simp only [he1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a2, s5, h5, h⟩ := ProtectedTransfer.Verify.bind_ok h
      obtain ⟨rfl, rfl⟩ := rawLoadU64_spec h5
      obtain ⟨b2, s6, h6, h⟩ := ProtectedTransfer.Verify.bind_ok h
      obtain ⟨rfl, rfl⟩ := rawLoadU64_spec h6
      by_cases he2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)
      · simp only [he2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a3, s7, h7, h⟩ := ProtectedTransfer.Verify.bind_ok h
        obtain ⟨rfl, rfl⟩ := rawLoadU64_spec h7
        obtain ⟨b3, s8, h8, h⟩ := ProtectedTransfer.Verify.bind_ok h
        obtain ⟨rfl, rfl⟩ := rawLoadU64_spec h8
        obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h
        refine ⟨hs.symm, fun hbtrue k hk => ?_⟩
        have he3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24) := by
          have : (s.readU64 (p1 + 24) == s.readU64 (p2 + 24)) = true := by
            rw [hb]; exact hbtrue
          exact beq_iff_eq.mp this
        have hkn : k.toNat < 32 := by
          have := UInt64.lt_iff_toNat_lt.mp hk
          simpa using this
        by_cases hk8 : k.toNat < 8
        · exact readU64_bytes he0 k (UInt64.lt_iff_toNat_lt.mpr (by simpa using hk8))
        · have hc8 : (8 : UInt64).toNat ≤ k.toNat := by show 8 ≤ k.toNat; omega
          rw [addr_split hc8, addr_split hc8]
          by_cases hk16 : (k - 8).toNat < 8
          · exact readU64_bytes he1 (k - 8)
              (UInt64.lt_iff_toNat_lt.mpr (by simpa using hk16))
          · have hc8' : (8 : UInt64).toNat ≤ (k - 8).toNat := by show 8 ≤ (k - 8).toNat; omega
            rw [addr_split hc8', addr_split hc8']
            by_cases hk24 : (k - 8 - 8).toNat < 8
            · have haddr1 : p1 + 8 + 8 = p1 + 16 := by rw [UInt64.add_assoc, show (8 : UInt64) + 8 = 16 by decide]
              have haddr2 : p2 + 8 + 8 = p2 + 16 := by rw [UInt64.add_assoc, show (8 : UInt64) + 8 = 16 by decide]
              rw [haddr1, haddr2]
              exact readU64_bytes he2 (k - 8 - 8)
                (UInt64.lt_iff_toNat_lt.mpr (by simpa using hk24))
            · have hc8'' : (8 : UInt64).toNat ≤ (k - 8 - 8).toNat := by
                show 8 ≤ (k - 8 - 8).toNat; omega
              rw [addr_split hc8'', addr_split hc8'']
              have haddr1 : p1 + 8 + 8 + 8 = p1 + 24 := by
                rw [UInt64.add_assoc, UInt64.add_assoc,
                  show (8 : UInt64) + (8 + 8) = 24 by decide]
              have haddr2 : p2 + 8 + 8 + 8 = p2 + 24 := by
                rw [UInt64.add_assoc, UInt64.add_assoc,
                  show (8 : UInt64) + (8 + 8) = 24 by decide]
              rw [haddr1, haddr2]
              apply readU64_bytes he3
              apply sub_lt_of_lt hc8''
              have hsub1 : (k - 8).toNat = k.toNat - 8 := by
                rw [UInt64.toNat_sub_of_le _ _
                  (UInt64.le_iff_toNat_le.mpr hc8),
                  show (8 : UInt64).toNat = 8 by decide]
              have hsub2 : (k - 8 - 8).toNat = k.toNat - 16 := by
                rw [UInt64.toNat_sub_of_le _ _
                  (UInt64.le_iff_toNat_le.mpr hc8'), hsub1,
                  show (8 : UInt64).toNat = 8 by decide]
                omega
              rw [hsub2]
              show k.toNat - 16 < 8 + 8
              omega
      · have hne : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true := by
          simp [he2]
        simp only [hne, ↓reduceIte] at h
        obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h
        exact ⟨hs.symm, fun hbtrue => by rw [← hb] at hbtrue; cases hbtrue⟩
    · have hne : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true := by
        simp [he1]
      simp only [hne, ↓reduceIte] at h
      obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h
      exact ⟨hs.symm, fun hbtrue => by rw [← hb] at hbtrue; cases hbtrue⟩
  · have hne : (s.readU64 p1 != s.readU64 p2) = true := by simp [he0]
    simp only [hne, ↓reduceIte] at h
    obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h
    exact ⟨hs.symm, fun hbtrue => by rw [← hb] at hbtrue; cases hbtrue⟩

private theorem isSigner_spec {acc : AccountView} {s s' : SvmState} {b : Bool}
    (h : AccountView.isSigner acc s = .ok b s') :
    s = s' ∧ b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) := by
  unfold AccountView.isSigner at h
  obtain ⟨x, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_spec h1
  obtain ⟨hb, hs⟩ := ProtectedTransfer.Verify.pure_ok h2
  exact ⟨hs.symm, hb.symm⟩

private theorem isWritable_preserves {acc : AccountView} {s s' : SvmState} {b : Bool}
    (h : AccountView.isWritable acc s = .ok b s') : s = s' := by
  unfold AccountView.isWritable at h
  obtain ⟨x, s1, h1, h2⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, rfl⟩ := rawLoadU8_spec h1
  obtain ⟨-, hs⟩ := ProtectedTransfer.Verify.pure_ok h2
  exact hs.symm

/-- The body of the private `checkVault`, restated: it only reads, so it
    preserves the state. Applied to a `checkVault` success by definitional
    unfolding. -/
private theorem checkVault_body_preserves {vault : AccountView} {progId : Ptr}
    {s s' : SvmState}
    (h : (do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == ProtectedTransfer.vSize)
        Err.invalidAccountData
      SolanaM.require
        ((← AccountView.readDataU64 vault ProtectedTransfer.offMagic) ==
          ProtectedTransfer.magic)
        Err.uninitializedAccount : SolanaM Unit) s = .ok () s') :
    s = s' := by
  obtain ⟨_, s1, h1, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, hs1⟩ :=
    (AccountView.requireNonDup_ok_iff vault Err.invalidAccountData s s1).mp h1
  subst s1
  obtain ⟨w, s2, h2, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain rfl := isWritable_preserves h2
  obtain ⟨_, s3, h3, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, hs3⟩ := ProtectedTransfer.Verify.require_ok h3
  subst s3
  obtain ⟨own, s4, h4, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨rfl, -⟩ := pubkeyEq_spec h4
  obtain ⟨_, s5, h5, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, hs5⟩ := ProtectedTransfer.Verify.require_ok h5
  subst s5
  obtain ⟨dl, s6, h6, h⟩ := ProtectedTransfer.Verify.bind_ok h
  have hdl : s = s6 := by
    unfold AccountView.dataLen at h6
    exact (rawLoadU64_spec h6).2
  subst s6
  obtain ⟨_, s7, h7, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, hs7⟩ := ProtectedTransfer.Verify.require_ok h7
  subst s7
  obtain ⟨mg, s8, h8, h⟩ := ProtectedTransfer.Verify.bind_ok h
  have hmg : s = s8 := by
    unfold AccountView.readDataU64 at h8
    exact (rawLoadU64_spec h8).2
  subst s8
  obtain ⟨-, hs⟩ := ProtectedTransfer.Verify.require_ok h
  exact hs.symm

/-- The body of the private `settle` (with `readUnixTime`/`credit` inlined),
    restated: a successful cancel/reclaim payout needs `senderOk = true`.
    Applied to a `settle` success by definitional unfolding. -/
private theorem settle_body_senderOk {vault sender : AccountView} {op : UInt8}
    {senderOk : Bool} {s s' : SvmState}
    (hop : op = ProtectedTransfer.opCancel ∨ op = ProtectedTransfer.opReclaim)
    (h : (do
      let now ← (do
        let buf ← stackAlloc 40
        let rc ← getClock buf
        SolanaM.require (rc == 0) Err.unsupportedSysvar
        loadU64 buf 32 : SolanaM UInt64)
      let releaseAt ← AccountView.readDataU64 vault ProtectedTransfer.offRelAt
      let amount ← AccountView.readDataU64 vault ProtectedTransfer.offAmount
      let lam ← AccountView.lamports vault
      let (r, sd) ← ProtectedTransfer.payoutStep op senderOk now releaseAt amount lam
      AccountView.writeDataU64 vault ProtectedTransfer.offMagic 0
      AccountView.setLamports vault 0
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal r
        AccountView.setLamports sender nb : SolanaM Unit)
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal sd
        AccountView.setLamports sender nb : SolanaM Unit) : SolanaM Unit) s = .ok () s') :
    senderOk = true := by
  obtain ⟨now, s1, -, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨releaseAt, s2, -, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨amount, s3, -, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨lam, s4, -, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨p, s5, hpay, -⟩ := ProtectedTransfer.Verify.bind_ok h
  rcases hop with rfl | rfl
  · exact (ProtectedTransfer.Verify.cancel_requires_sender hpay).1
  · exact (ProtectedTransfer.Verify.reclaim_requires_sender_and_delay hpay).1

end B006

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  unfold ProtectedTransfer.cancel at h
  obtain ⟨vault, s1, hnext, h⟩ := ProtectedTransfer.Verify.bind_ok h
  have hs1 : s1 = s := by
    have h2 := hnext
    rw [AccountView.nextCursor_exact] at h2
    injection h2 with _ hs
    exact hs.symm
  subst s1
  obtain ⟨_, s2, h2, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, hs2⟩ :=
    (AccountView.requireNonDup_ok_iff sender Err.invalidAccountData s s2).mp h2
  subst s2
  obtain ⟨_, s3, h3, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain rfl := B006.checkVault_body_preserves h3
  obtain ⟨w, s4, h4, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain rfl := B006.isWritable_preserves h4
  obtain ⟨_, s5, h5, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨-, hs5⟩ := ProtectedTransfer.Verify.require_ok h5
  subst s5
  obtain ⟨isSender, s6, h6, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨rfl, hbytes⟩ := B006.pubkeyEq_spec h6
  obtain ⟨signed, s7, h7, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨rfl, hsigned⟩ := B006.isSigner_spec h7
  have hok : (isSender && signed) = true := B006.settle_body_senderOk hop h
  have his : isSender = true := by
    cases isSender <;> simp_all
  have hsg : signed = true := by
    cases signed <;> simp_all
  refine ⟨?_, vault, ?_, hbytes his⟩
  · rw [hsigned] at hsg
    simp only [bne_iff_ne, ne_eq] at hsg
    exact hsg
  · exact hnext
