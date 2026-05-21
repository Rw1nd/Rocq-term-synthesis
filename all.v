From Stdlib Require Import Arith.
From Stdlib Require Import ZArith.
From Stdlib Require Import BinNat.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
Import ListNotations.

Open Scope nat_scope.

(* ======================================================================== *)
(*  1. 自然数 (nat)：算术、序、归纳                                         *)
(* ======================================================================== *)

Definition nat_add_0_l : Prop := forall n : nat, 0 + n = n.
Definition nat_add_0_r : Prop := forall n : nat, n + 0 = n.
Definition nat_add_succ_l : Prop := forall n m : nat, S n + m = S (n + m).
Definition nat_add_succ_r : Prop := forall n m : nat, n + S m = S (n + m).
Definition nat_add_comm : Prop := forall n m : nat, n + m = m + n.
Definition nat_add_assoc : Prop := forall n m p : nat, n + (m + p) = (n + m) + p.
Definition nat_add_shuffle : Prop := forall n m p : nat, n + (m + p) = m + (n + p).
Definition nat_add_cancel_l : Prop := forall n m p : nat, n + m = n + p -> m = p.
Definition nat_add_cancel_r : Prop := forall n m p : nat, m + n = p + n -> m = p.

Definition nat_mul_0_l : Prop := forall n : nat, 0 * n = 0.
Definition nat_mul_0_r : Prop := forall n : nat, n * 0 = 0.
Definition nat_mul_1_l : Prop := forall n : nat, 1 * n = n.
Definition nat_mul_1_r : Prop := forall n : nat, n * 1 = n.
Definition nat_mul_succ_l : Prop := forall n m : nat, S n * m = m + n * m.
Definition nat_mul_succ_r : Prop := forall n m : nat, n * S m = n + n * m.
Definition nat_mul_comm : Prop := forall n m : nat, n * m = m * n.
Definition nat_mul_assoc : Prop := forall n m p : nat, n * (m * p) = (n * m) * p.
Definition nat_mul_add_distr_l : Prop :=
  forall n m p : nat, n * (m + p) = n * m + n * p.
Definition nat_mul_add_distr_r : Prop :=
  forall n m p : nat, (n + m) * p = n * p + m * p.
Definition nat_mul_cancel_l : Prop :=
  forall n m p : nat, n <> 0 -> n * m = n * p -> m = p.

Definition nat_sub_0_r : Prop := forall n : nat, n - 0 = n.
Definition nat_sub_0_l : Prop := forall n : nat, 0 - n = 0.
Definition nat_sub_diag : Prop := forall n : nat, n - n = 0.
Definition nat_sub_succ : Prop := forall n m : nat, S n - S m = n - m.
Definition nat_sub_add : Prop := forall n m : nat, m <= n -> (n - m) + m = n.
Definition nat_add_sub : Prop := forall n m : nat, (n + m) - m = n.

Definition nat_pred_0 : Prop := pred 0 = 0.
Definition nat_pred_succ : Prop := forall n : nat, pred (S n) = n.
Definition nat_succ_inj : Prop := forall n m : nat, S n = S m -> n = m.
Definition nat_succ_neq_0 : Prop := forall n : nat, S n <> 0.

Definition nat_min_0_l : Prop := forall n : nat, min 0 n = 0.
Definition nat_min_0_r : Prop := forall n : nat, min n 0 = 0.
Definition nat_max_0_l : Prop := forall n : nat, max 0 n = n.
Definition nat_max_0_r : Prop := forall n : nat, max n 0 = n.
Definition nat_min_comm : Prop := forall n m : nat, min n m = min m n.
Definition nat_max_comm : Prop := forall n m : nat, max n m = max m n.
Definition nat_min_assoc : Prop :=
  forall n m p : nat, min n (min m p) = min (min n m) p.
Definition nat_max_assoc : Prop :=
  forall n m p : nat, max n (max m p) = max (max n m) p.
Definition nat_min_idemp : Prop := forall n : nat, min n n = n.
Definition nat_max_idemp : Prop := forall n : nat, max n n = n.
Definition nat_min_max_absorb : Prop :=
  forall n m : nat, min n (max n m) = n.
Definition nat_max_min_absorb : Prop :=
  forall n m : nat, max n (min n m) = n.
Definition nat_min_le_l : Prop := forall n m : nat, min n m <= n.
Definition nat_min_le_r : Prop := forall n m : nat, min n m <= m.
Definition nat_le_max_l : Prop := forall n m : nat, n <= max n m.
Definition nat_le_max_r : Prop := forall n m : nat, m <= max n m.

Definition nat_le_refl : Prop := forall n : nat, n <= n.
Definition nat_le_trans : Prop :=
  forall n m p : nat, n <= m -> m <= p -> n <= p.
Definition nat_le_antisym : Prop :=
  forall n m : nat, n <= m -> m <= n -> n = m.
Definition nat_le_0_l : Prop := forall n : nat, 0 <= n.
Definition nat_le_succ : Prop := forall n m : nat, n <= m -> n <= S m.
Definition nat_le_total : Prop := forall n m : nat, n <= m \/ m <= n.
Definition nat_lt_irrefl : Prop := forall n : nat, ~ n < n.
Definition nat_lt_trans : Prop :=
  forall n m p : nat, n < m -> m < p -> n < p.
Definition nat_le_lt_trans : Prop :=
  forall n m p : nat, n <= m -> m < p -> n < p.
Definition nat_lt_succ_diag : Prop := forall n : nat, n < S n.
Definition nat_le_add_l : Prop := forall n m : nat, n <= n + m.
Definition nat_le_add_r : Prop := forall n m : nat, m <= n + m.
Definition nat_add_le_compat : Prop :=
  forall n m p q : nat, n <= m -> p <= q -> n + p <= m + q.
Definition nat_mul_le_compat : Prop :=
  forall n m p q : nat, n <= m -> p <= q -> n * p <= m * q.

Definition nat_eq_dec_prop : Prop := forall n m : nat, n = m \/ n <> m.
Definition nat_add_neutral_unique : Prop :=
  forall e : nat, (forall n : nat, e + n = n) -> e = 0.

Definition nat_pow_0_r : Prop := forall n : nat, Nat.pow n 0 = 1.
Definition nat_pow_1_r : Prop := forall n : nat, Nat.pow n 1 = n.
Definition nat_pow_succ_r : Prop :=
  forall n m : nat, Nat.pow n (S m) = n * Nat.pow n m.
Definition nat_pow_add_r : Prop :=
  forall n p q : nat, Nat.pow n (p + q) = Nat.pow n p * Nat.pow n q.
Definition nat_pow_mul_r : Prop :=
  forall n p q : nat, Nat.pow n (p * q) = Nat.pow (Nat.pow n p) q.

Definition nat_div_mod_eq : Prop :=
  forall a b : nat, b <> 0 -> a = b * (a / b) + a mod b.
Definition nat_mod_lt : Prop :=
  forall a b : nat, b <> 0 -> a mod b < b.
Definition nat_strong_ind : Prop :=
  forall P : nat -> Prop,
    (forall n : nat, (forall k : nat, k < n -> P k) -> P n) ->
    forall n : nat, P n.

(* ======================================================================== *)
(*  2. 整数 (Z)                                                              *)
(* ======================================================================== *)

Definition Z_add_0_l : Prop := forall x : Z, (0 + x = x)%Z.
Definition Z_add_0_r : Prop := forall x : Z, (x + 0 = x)%Z.
Definition Z_add_comm : Prop := forall x y : Z, (x + y = y + x)%Z.
Definition Z_add_assoc : Prop :=
  forall x y z : Z, (x + (y + z) = (x + y) + z)%Z.
Definition Z_add_opp_l : Prop := forall x : Z, (- x + x = 0)%Z.
Definition Z_add_opp_r : Prop := forall x : Z, (x + - x = 0)%Z.
Definition Z_opp_involutive : Prop := forall x : Z, (- - x = x)%Z.
Definition Z_opp_0 : Prop := (- 0 = 0)%Z.
Definition Z_opp_add : Prop :=
  forall x y : Z, (- (x + y) = - x + - y)%Z.
Definition Z_sub_diag : Prop := forall x : Z, (x - x = 0)%Z.
Definition Z_sub_0_r : Prop := forall x : Z, (x - 0 = x)%Z.
Definition Z_sub_def : Prop := forall x y : Z, (x - y = x + - y)%Z.

Definition Z_mul_0_l : Prop := forall x : Z, (0 * x = 0)%Z.
Definition Z_mul_0_r : Prop := forall x : Z, (x * 0 = 0)%Z.
Definition Z_mul_1_l : Prop := forall x : Z, (1 * x = x)%Z.
Definition Z_mul_1_r : Prop := forall x : Z, (x * 1 = x)%Z.
Definition Z_mul_comm : Prop := forall x y : Z, (x * y = y * x)%Z.
Definition Z_mul_assoc : Prop :=
  forall x y z : Z, (x * (y * z) = (x * y) * z)%Z.
Definition Z_mul_add_distr_l : Prop :=
  forall x y z : Z, (x * (y + z) = x * y + x * z)%Z.
Definition Z_mul_add_distr_r : Prop :=
  forall x y z : Z, ((x + y) * z = x * z + y * z)%Z.
Definition Z_mul_opp_l : Prop :=
  forall x y : Z, ((- x) * y = - (x * y))%Z.
Definition Z_mul_opp_r : Prop :=
  forall x y : Z, (x * - y = - (x * y))%Z.
Definition Z_mul_opp_opp : Prop :=
  forall x y : Z, ((- x) * (- y) = x * y)%Z.

Definition Z_le_refl : Prop := forall x : Z, (x <= x)%Z.
Definition Z_le_trans : Prop :=
  forall x y z : Z, (x <= y)%Z -> (y <= z)%Z -> (x <= z)%Z.
Definition Z_le_antisym : Prop :=
  forall x y : Z, (x <= y)%Z -> (y <= x)%Z -> x = y.
Definition Z_lt_irrefl : Prop := forall x : Z, ~ (x < x)%Z.
Definition Z_lt_trans : Prop :=
  forall x y z : Z, (x < y)%Z -> (y < z)%Z -> (x < z)%Z.
Definition Z_add_lt_compat_l : Prop :=
  forall x y z : Z, (y < z)%Z -> (x + y < x + z)%Z.
Definition Z_mul_pos_pos : Prop :=
  forall x y : Z, (0 < x)%Z -> (0 < y)%Z -> (0 < x * y)%Z.
Definition Z_eq_dec_prop : Prop := forall x y : Z, x = y \/ x <> y.

(* ======================================================================== *)
(*  3. 二进制自然数 (N)                                                      *)
(* ======================================================================== *)

Definition N_add_0_l : Prop := forall x : N, (0 + x = x)%N.
Definition N_add_0_r : Prop := forall x : N, (x + 0 = x)%N.
Definition N_add_comm : Prop := forall x y : N, (x + y = y + x)%N.
Definition N_add_assoc : Prop :=
  forall x y z : N, (x + (y + z) = (x + y) + z)%N.
Definition N_mul_0_l : Prop := forall x : N, (0 * x = 0)%N.
Definition N_mul_0_r : Prop := forall x : N, (x * 0 = 0)%N.
Definition N_mul_1_l : Prop := forall x : N, (1 * x = x)%N.
Definition N_mul_1_r : Prop := forall x : N, (x * 1 = x)%N.
Definition N_mul_comm : Prop := forall x y : N, (x * y = y * x)%N.
Definition N_mul_assoc : Prop :=
  forall x y z : N, (x * (y * z) = (x * y) * z)%N.
Definition N_mul_add_distr_l : Prop :=
  forall x y z : N, (x * (y + z) = x * y + x * z)%N.
Definition N_le_refl : Prop := forall x : N, (x <= x)%N.
Definition N_le_trans : Prop :=
  forall x y z : N, (x <= y)%N -> (y <= z)%N -> (x <= z)%N.
Definition N_succ_inj : Prop :=
  forall x y : N, N.succ x = N.succ y -> x = y.
Definition N_add_le_l : Prop := forall x y : N, (x <= x + y)%N.
Definition N_eq_dec_prop : Prop := forall x y : N, x = y \/ x <> y.

(* ======================================================================== *)
(*  4. 命题逻辑                                                              *)
(* ======================================================================== *)

Definition L_impl_refl : Prop := forall P : Prop, P -> P.
Definition L_impl_trans : Prop :=
  forall P Q R : Prop, (P -> Q) -> (Q -> R) -> P -> R.
Definition L_modus_ponens : Prop :=
  forall P Q : Prop, P -> (P -> Q) -> Q.
Definition L_modus_tollens : Prop :=
  forall P Q : Prop, (P -> Q) -> ~ Q -> ~ P.
Definition L_and_comm : Prop := forall P Q : Prop, P /\ Q -> Q /\ P.
Definition L_and_assoc : Prop :=
  forall P Q R : Prop, P /\ (Q /\ R) <-> (P /\ Q) /\ R.
Definition L_or_comm : Prop := forall P Q : Prop, P \/ Q -> Q \/ P.
Definition L_or_assoc : Prop :=
  forall P Q R : Prop, P \/ (Q \/ R) <-> (P \/ Q) \/ R.
Definition L_and_or_distrib : Prop :=
  forall P Q R : Prop, P /\ (Q \/ R) <-> (P /\ Q) \/ (P /\ R).
Definition L_or_and_distrib : Prop :=
  forall P Q R : Prop, P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R).
Definition L_and_idemp : Prop := forall P : Prop, P /\ P <-> P.
Definition L_or_idemp : Prop := forall P : Prop, P \/ P <-> P.
Definition L_and_true_r : Prop := forall P : Prop, P /\ True <-> P.
Definition L_and_true_l : Prop := forall P : Prop, True /\ P <-> P.
Definition L_and_false_r : Prop := forall P : Prop, P /\ False <-> False.
Definition L_and_false_l : Prop := forall P : Prop, False /\ P <-> False.
Definition L_or_true_r : Prop := forall P : Prop, P \/ True <-> True.
Definition L_or_true_l : Prop := forall P : Prop, True \/ P <-> True.
Definition L_or_false_r : Prop := forall P : Prop, P \/ False <-> P.
Definition L_or_false_l : Prop := forall P : Prop, False \/ P <-> P.
Definition L_iff_refl : Prop := forall P : Prop, P <-> P.
Definition L_iff_sym : Prop := forall P Q : Prop, (P <-> Q) -> (Q <-> P).
Definition L_iff_trans : Prop :=
  forall P Q R : Prop, (P <-> Q) -> (Q <-> R) -> (P <-> R).
Definition L_not_false : Prop := ~ False.
Definition L_ex_falso : Prop := forall P : Prop, False -> P.
Definition L_double_neg_intro : Prop := forall P : Prop, P -> ~ ~ P.
Definition L_contrapositive : Prop :=
  forall P Q : Prop, (P -> Q) -> (~ Q -> ~ P).
Definition L_and_proj_l : Prop := forall P Q : Prop, P /\ Q -> P.
Definition L_and_proj_r : Prop := forall P Q : Prop, P /\ Q -> Q.
Definition L_or_intro_l : Prop := forall P Q : Prop, P -> P \/ Q.
Definition L_or_intro_r : Prop := forall P Q : Prop, Q -> P \/ Q.
Definition L_forall_and_distrib : Prop :=
  forall (A : Type) (P Q : A -> Prop),
    (forall x : A, P x /\ Q x) <-> (forall x : A, P x) /\ (forall x : A, Q x).
Definition L_exists_or_distrib : Prop :=
  forall (A : Type) (P Q : A -> Prop),
    (exists x : A, P x \/ Q x) <-> (exists x : A, P x) \/ (exists x : A, Q x).
Definition L_exists_intro : Prop :=
  forall (A : Type) (P : A -> Prop) (a : A), P a -> exists x : A, P x.
Definition L_universal_inst : Prop :=
  forall (A : Type) (P : A -> Prop) (a : A), (forall x : A, P x) -> P a.

(* ======================================================================== *)
(*  5. 布尔                                                                  *)
(* ======================================================================== *)

Definition B_andb_comm : Prop := forall a b : bool, andb a b = andb b a.
Definition B_andb_assoc : Prop :=
  forall a b c : bool, andb a (andb b c) = andb (andb a b) c.
Definition B_orb_comm : Prop := forall a b : bool, orb a b = orb b a.
Definition B_orb_assoc : Prop :=
  forall a b c : bool, orb a (orb b c) = orb (orb a b) c.
Definition B_andb_orb_distrib : Prop :=
  forall a b c : bool, andb a (orb b c) = orb (andb a b) (andb a c).
Definition B_orb_andb_distrib : Prop :=
  forall a b c : bool, orb a (andb b c) = andb (orb a b) (orb a c).
Definition B_andb_true_r : Prop := forall a : bool, andb a true = a.
Definition B_andb_true_l : Prop := forall a : bool, andb true a = a.
Definition B_andb_false_r : Prop := forall a : bool, andb a false = false.
Definition B_andb_false_l : Prop := forall a : bool, andb false a = false.
Definition B_orb_true_r : Prop := forall a : bool, orb a true = true.
Definition B_orb_true_l : Prop := forall a : bool, orb true a = true.
Definition B_orb_false_r : Prop := forall a : bool, orb a false = a.
Definition B_orb_false_l : Prop := forall a : bool, orb false a = a.
Definition B_negb_involutive : Prop :=
  forall a : bool, negb (negb a) = a.
Definition B_negb_andb : Prop :=
  forall a b : bool, negb (andb a b) = orb (negb a) (negb b).
Definition B_negb_orb : Prop :=
  forall a b : bool, negb (orb a b) = andb (negb a) (negb b).
Definition B_xorb_comm : Prop := forall a b : bool, xorb a b = xorb b a.
Definition B_xorb_assoc : Prop :=
  forall a b c : bool, xorb a (xorb b c) = xorb (xorb a b) c.
Definition B_xorb_false_r : Prop := forall a : bool, xorb a false = a.
Definition B_xorb_nilpotent : Prop := forall a : bool, xorb a a = false.
Definition B_eq_dec_bool : Prop := forall a b : bool, a = b \/ a <> b.

(* ======================================================================== *)
(*  6. 列表 (list)                                                           *)
(* ======================================================================== *)

Definition LST_app_nil_l : Prop :=
  forall (A : Type) (l : list A), [] ++ l = l.
Definition LST_app_nil_r : Prop :=
  forall (A : Type) (l : list A), l ++ [] = l.
Definition LST_app_assoc : Prop :=
  forall (A : Type) (l1 l2 l3 : list A),
    l1 ++ (l2 ++ l3) = (l1 ++ l2) ++ l3.
Definition LST_app_cons : Prop :=
  forall (A : Type) (x : A) (l1 l2 : list A),
    (x :: l1) ++ l2 = x :: (l1 ++ l2).
Definition LST_length_nil : Prop := forall A : Type, length (@nil A) = 0.
Definition LST_length_cons : Prop :=
  forall (A : Type) (x : A) (l : list A), length (x :: l) = S (length l).
Definition LST_length_app : Prop :=
  forall (A : Type) (l1 l2 : list A),
    length (l1 ++ l2) = length l1 + length l2.

Definition LST_rev_nil : Prop := forall A : Type, rev (@nil A) = [].
Definition LST_rev_cons : Prop :=
  forall (A : Type) (x : A) (l : list A), rev (x :: l) = rev l ++ [x].
Definition LST_rev_app : Prop :=
  forall (A : Type) (l1 l2 : list A), rev (l1 ++ l2) = rev l2 ++ rev l1.
Definition LST_rev_involutive : Prop :=
  forall (A : Type) (l : list A), rev (rev l) = l.
Definition LST_length_rev : Prop :=
  forall (A : Type) (l : list A), length (rev l) = length l.

Definition LST_map_nil : Prop :=
  forall (A B : Type) (f : A -> B), map f [] = [].
Definition LST_map_cons : Prop :=
  forall (A B : Type) (f : A -> B) (x : A) (l : list A),
    map f (x :: l) = f x :: map f l.
Definition LST_map_app : Prop :=
  forall (A B : Type) (f : A -> B) (l1 l2 : list A),
    map f (l1 ++ l2) = map f l1 ++ map f l2.
Definition LST_map_length : Prop :=
  forall (A B : Type) (f : A -> B) (l : list A),
    length (map f l) = length l.
Definition LST_map_id : Prop :=
  forall (A : Type) (l : list A), map (fun x : A => x) l = l.
Definition LST_map_compose : Prop :=
  forall (A B C : Type) (f : A -> B) (g : B -> C) (l : list A),
    map g (map f l) = map (fun x : A => g (f x)) l.
Definition LST_map_rev : Prop :=
  forall (A B : Type) (f : A -> B) (l : list A),
    map f (rev l) = rev (map f l).

Definition LST_In_nil : Prop :=
  forall (A : Type) (x : A), ~ In x [].
Definition LST_In_cons : Prop :=
  forall (A : Type) (x y : A) (l : list A),
    In x (y :: l) <-> y = x \/ In x l.
Definition LST_In_app : Prop :=
  forall (A : Type) (x : A) (l1 l2 : list A),
    In x (l1 ++ l2) <-> In x l1 \/ In x l2.
Definition LST_In_rev : Prop :=
  forall (A : Type) (x : A) (l : list A), In x (rev l) <-> In x l.
Definition LST_In_map : Prop :=
  forall (A B : Type) (f : A -> B) (l : list A) (x : A),
    In x l -> In (f x) (map f l).
Definition LST_in_map_iff : Prop :=
  forall (A B : Type) (f : A -> B) (l : list A) (y : B),
    In y (map f l) <-> exists x : A, f x = y /\ In x l.

Definition LST_filter_nil : Prop :=
  forall (A : Type) (p : A -> bool), filter p [] = [].
Definition LST_filter_cons : Prop :=
  forall (A : Type) (p : A -> bool) (x : A) (l : list A),
    filter p (x :: l) =
      (if p x then x :: filter p l else filter p l).
Definition LST_filter_app : Prop :=
  forall (A : Type) (p : A -> bool) (l1 l2 : list A),
    filter p (l1 ++ l2) = filter p l1 ++ filter p l2.
Definition LST_filter_length_le : Prop :=
  forall (A : Type) (p : A -> bool) (l : list A),
    length (filter p l) <= length l.
Definition LST_filter_In : Prop :=
  forall (A : Type) (p : A -> bool) (x : A) (l : list A),
    In x (filter p l) <-> In x l /\ p x = true.

Definition LST_existsb_app : Prop :=
  forall (A : Type) (p : A -> bool) (l1 l2 : list A),
    existsb p (l1 ++ l2) = orb (existsb p l1) (existsb p l2).
Definition LST_forallb_app : Prop :=
  forall (A : Type) (p : A -> bool) (l1 l2 : list A),
    forallb p (l1 ++ l2) = andb (forallb p l1) (forallb p l2).
Definition LST_existsb_exists : Prop :=
  forall (A : Type) (p : A -> bool) (l : list A),
    existsb p l = true <-> exists x : A, In x l /\ p x = true.
Definition LST_forallb_forall : Prop :=
  forall (A : Type) (p : A -> bool) (l : list A),
    forallb p l = true <-> (forall x : A, In x l -> p x = true).

Definition LST_firstn_0 : Prop :=
  forall (A : Type) (l : list A), firstn 0 l = [].
Definition LST_skipn_0 : Prop :=
  forall (A : Type) (l : list A), skipn 0 l = l.
Definition LST_firstn_nil : Prop :=
  forall (A : Type) (n : nat), firstn n (@nil A) = [].
Definition LST_skipn_nil : Prop :=
  forall (A : Type) (n : nat), skipn n (@nil A) = [].
Definition LST_firstn_all : Prop :=
  forall (A : Type) (l : list A), firstn (length l) l = l.
Definition LST_skipn_all : Prop :=
  forall (A : Type) (l : list A), skipn (length l) l = [].
Definition LST_firstn_skipn : Prop :=
  forall (A : Type) (n : nat) (l : list A),
    firstn n l ++ skipn n l = l.
Definition LST_firstn_length_le : Prop :=
  forall (A : Type) (n : nat) (l : list A),
    n <= length l -> length (firstn n l) = n.
Definition LST_skipn_length : Prop :=
  forall (A : Type) (n : nat) (l : list A),
    length (skipn n l) = length l - n.

Definition LST_nth_default : Prop :=
  forall (A : Type) (l : list A) (d : A),
    nth 0 (l ++ [d]) d = nth 0 (l ++ [d]) d.
Definition LST_nth_error_None : Prop :=
  forall (A : Type) (l : list A) (n : nat),
    length l <= n -> nth_error l n = None.
Definition LST_nth_error_Some : Prop :=
  forall (A : Type) (l : list A) (n : nat),
    n < length l -> exists x : A, nth_error l n = Some x.

Definition LST_seq_length : Prop :=
  forall start len : nat, length (seq start len) = len.
Definition LST_seq_0 : Prop := forall start : nat, seq start 0 = [].
Definition LST_seq_S : Prop :=
  forall start len : nat,
    seq start (S len) = start :: seq (S start) len.

Definition LST_repeat_length : Prop :=
  forall (A : Type) (x : A) (n : nat), length (repeat x n) = n.
Definition LST_repeat_cons : Prop :=
  forall (A : Type) (x : A) (n : nat),
    repeat x (S n) = x :: repeat x n.
Definition LST_In_repeat : Prop :=
  forall (A : Type) (x y : A) (n : nat),
    In y (repeat x n) -> y = x.

Definition LST_combine_nil_l : Prop :=
  forall (A B : Type) (l : list B), combine (@nil A) l = [].
Definition LST_combine_nil_r : Prop :=
  forall (A B : Type) (l : list A), combine l (@nil B) = [].
Definition LST_combine_length : Prop :=
  forall (A B : Type) (l1 : list A) (l2 : list B),
    length (combine l1 l2) = min (length l1) (length l2).
Definition LST_split_length_l : Prop :=
  forall (A B : Type) (l : list (A * B)),
    length (fst (split l)) = length l.
Definition LST_split_length_r : Prop :=
  forall (A B : Type) (l : list (A * B)),
    length (snd (split l)) = length l.

Definition LST_NoDup_nil : Prop := forall A : Type, NoDup (@nil A).
Definition LST_NoDup_cons : Prop :=
  forall (A : Type) (x : A) (l : list A),
    NoDup (x :: l) <-> ~ In x l /\ NoDup l.

Definition LST_last_nil : Prop :=
  forall (A : Type) (d : A), last (@nil A) d = d.
Definition LST_last_app_single : Prop :=
  forall (A : Type) (l : list A) (x d : A),
    last (l ++ [x]) d = x.
Definition LST_removelast_app : Prop :=
  forall (A : Type) (l : list A) (x : A),
    removelast (l ++ [x]) = l.

Definition LST_concat_nil : Prop :=
  forall A : Type, concat (@nil (list A)) = [].
Definition LST_concat_cons : Prop :=
  forall (A : Type) (l : list A) (ll : list (list A)),
    concat (l :: ll) = l ++ concat ll.
Definition LST_concat_app : Prop :=
  forall (A : Type) (l1 l2 : list (list A)),
    concat (l1 ++ l2) = concat l1 ++ concat l2.

Definition LST_flat_map_nil : Prop :=
  forall (A B : Type) (f : A -> list B), flat_map f [] = [].
Definition LST_flat_map_cons : Prop :=
  forall (A B : Type) (f : A -> list B) (x : A) (l : list A),
    flat_map f (x :: l) = f x ++ flat_map f l.
Definition LST_flat_map_app : Prop :=
  forall (A B : Type) (f : A -> list B) (l1 l2 : list A),
    flat_map f (l1 ++ l2) = flat_map f l1 ++ flat_map f l2.

Definition LST_fold_left_app : Prop :=
  forall (A B : Type) (f : A -> B -> A) (l1 l2 : list B) (a : A),
    fold_left f (l1 ++ l2) a = fold_left f l2 (fold_left f l1 a).
Definition LST_fold_right_app : Prop :=
  forall (A B : Type) (f : B -> A -> A) (a : A) (l1 l2 : list B),
    fold_right f a (l1 ++ l2) = fold_right f (fold_right f a l2) l1.

Definition LST_app_eq_nil : Prop :=
  forall (A : Type) (l1 l2 : list A),
    l1 ++ l2 = [] -> l1 = [] /\ l2 = [].
Definition LST_app_inj_tail : Prop :=
  forall (A : Type) (l1 l2 : list A) (x y : A),
    l1 ++ [x] = l2 ++ [y] -> l1 = l2 /\ x = y.

Definition LST_rev_inj : Prop :=
  forall (A : Type) (l1 l2 : list A), rev l1 = rev l2 -> l1 = l2.
Definition LST_length_zero_iff_nil : Prop :=
  forall (A : Type) (l : list A), length l = 0 <-> l = [].

Definition LST_map_const : Prop :=
  forall (A B : Type) (b : B) (l : list A),
    map (fun _ : A => b) l = repeat b (length l).
Definition LST_filter_idemp : Prop :=
  forall (A : Type) (p : A -> bool) (l : list A),
    filter p (filter p l) = filter p l.
Definition LST_filter_negb_partition : Prop :=
  forall (A : Type) (p : A -> bool) (l : list A),
    length (filter p l) + length (filter (fun x : A => negb (p x)) l)
    = length l.

(* ======================================================================== *)
(*  7. 二叉树 (tree)                                                          *)
(* ======================================================================== *)

Inductive tree (A : Type) : Type :=
  | leaf : tree A
  | node : tree A -> A -> tree A -> tree A.

Arguments leaf {A}.
Arguments node {A} _ _ _.

Fixpoint tree_size {A : Type} (t : tree A) : nat :=
  match t with
  | leaf => 0
  | node l _ r => S (tree_size l + tree_size r)
  end.

Fixpoint tree_height {A : Type} (t : tree A) : nat :=
  match t with
  | leaf => 0
  | node l _ r => S (max (tree_height l) (tree_height r))
  end.

Fixpoint tree_mirror {A : Type} (t : tree A) : tree A :=
  match t with
  | leaf => leaf
  | node l x r => node (tree_mirror r) x (tree_mirror l)
  end.

Fixpoint tree_map {A B : Type} (f : A -> B) (t : tree A) : tree B :=
  match t with
  | leaf => leaf
  | node l x r => node (tree_map f l) (f x) (tree_map f r)
  end.

Fixpoint tree_to_list {A : Type} (t : tree A) : list A :=
  match t with
  | leaf => []
  | node l x r => tree_to_list l ++ x :: tree_to_list r
  end.

Fixpoint tree_preorder {A : Type} (t : tree A) : list A :=
  match t with
  | leaf => []
  | node l x r => x :: (tree_preorder l ++ tree_preorder r)
  end.

Fixpoint tree_postorder {A : Type} (t : tree A) : list A :=
  match t with
  | leaf => []
  | node l x r => (tree_postorder l ++ tree_postorder r) ++ [x]
  end.

Fixpoint tree_In {A : Type} (a : A) (t : tree A) : Prop :=
  match t with
  | leaf => False
  | node l x r => x = a \/ tree_In a l \/ tree_In a r
  end.

Fixpoint tree_count {A : Type} (p : A -> bool) (t : tree A) : nat :=
  match t with
  | leaf => 0
  | node l x r =>
      (if p x then 1 else 0) + tree_count p l + tree_count p r
  end.

(* --- 基础结构性质 --- *)

Definition T_size_leaf : Prop := forall A : Type, tree_size (@leaf A) = 0.
Definition T_size_node : Prop :=
  forall (A : Type) (l : tree A) (x : A) (r : tree A),
    tree_size (node l x r) = S (tree_size l + tree_size r).
Definition T_height_leaf : Prop :=
  forall A : Type, tree_height (@leaf A) = 0.
Definition T_height_node : Prop :=
  forall (A : Type) (l : tree A) (x : A) (r : tree A),
    tree_height (node l x r) = S (max (tree_height l) (tree_height r)).
Definition T_singleton_size : Prop :=
  forall (A : Type) (x : A), tree_size (node leaf x leaf) = 1.
Definition T_singleton_height : Prop :=
  forall (A : Type) (x : A), tree_height (node leaf x leaf) = 1.

(* --- 镜像性质 --- *)

Definition T_mirror_leaf : Prop :=
  forall A : Type, tree_mirror (@leaf A) = leaf.
Definition T_mirror_node : Prop :=
  forall (A : Type) (l : tree A) (x : A) (r : tree A),
    tree_mirror (node l x r) = node (tree_mirror r) x (tree_mirror l).
Definition T_mirror_involutive : Prop :=
  forall (A : Type) (t : tree A), tree_mirror (tree_mirror t) = t.
Definition T_size_mirror : Prop :=
  forall (A : Type) (t : tree A), tree_size (tree_mirror t) = tree_size t.
Definition T_height_mirror : Prop :=
  forall (A : Type) (t : tree A),
    tree_height (tree_mirror t) = tree_height t.

(* --- map 性质 --- *)

Definition T_map_leaf : Prop :=
  forall (A B : Type) (f : A -> B), tree_map f leaf = leaf.
Definition T_map_node : Prop :=
  forall (A B : Type) (f : A -> B) (l : tree A) (x : A) (r : tree A),
    tree_map f (node l x r) =
      node (tree_map f l) (f x) (tree_map f r).
Definition T_size_map : Prop :=
  forall (A B : Type) (f : A -> B) (t : tree A),
    tree_size (tree_map f t) = tree_size t.
Definition T_height_map : Prop :=
  forall (A B : Type) (f : A -> B) (t : tree A),
    tree_height (tree_map f t) = tree_height t.
Definition T_map_id : Prop :=
  forall (A : Type) (t : tree A), tree_map (fun x : A => x) t = t.
Definition T_map_compose : Prop :=
  forall (A B C : Type) (f : A -> B) (g : B -> C) (t : tree A),
    tree_map g (tree_map f t) =
      tree_map (fun x : A => g (f x)) t.
Definition T_map_mirror : Prop :=
  forall (A B : Type) (f : A -> B) (t : tree A),
    tree_map f (tree_mirror t) = tree_mirror (tree_map f t).

(* --- to_list / preorder / postorder 性质 --- *)

Definition T_to_list_leaf : Prop :=
  forall A : Type, tree_to_list (@leaf A) = [].
Definition T_to_list_node : Prop :=
  forall (A : Type) (l : tree A) (x : A) (r : tree A),
    tree_to_list (node l x r) =
      tree_to_list l ++ x :: tree_to_list r.
Definition T_length_to_list : Prop :=
  forall (A : Type) (t : tree A),
    length (tree_to_list t) = tree_size t.
Definition T_to_list_mirror : Prop :=
  forall (A : Type) (t : tree A),
    tree_to_list (tree_mirror t) = rev (tree_to_list t).
Definition T_to_list_map : Prop :=
  forall (A B : Type) (f : A -> B) (t : tree A),
    tree_to_list (tree_map f t) = map f (tree_to_list t).

Definition T_preorder_leaf : Prop :=
  forall A : Type, tree_preorder (@leaf A) = [].
Definition T_preorder_node : Prop :=
  forall (A : Type) (l : tree A) (x : A) (r : tree A),
    tree_preorder (node l x r) =
      x :: (tree_preorder l ++ tree_preorder r).
Definition T_length_preorder : Prop :=
  forall (A : Type) (t : tree A),
    length (tree_preorder t) = tree_size t.
Definition T_preorder_map : Prop :=
  forall (A B : Type) (f : A -> B) (t : tree A),
    tree_preorder (tree_map f t) = map f (tree_preorder t).

Definition T_postorder_leaf : Prop :=
  forall A : Type, tree_postorder (@leaf A) = [].
Definition T_postorder_node : Prop :=
  forall (A : Type) (l : tree A) (x : A) (r : tree A),
    tree_postorder (node l x r) =
      (tree_postorder l ++ tree_postorder r) ++ [x].
Definition T_length_postorder : Prop :=
  forall (A : Type) (t : tree A),
    length (tree_postorder t) = tree_size t.
Definition T_postorder_mirror : Prop :=
  forall (A : Type) (t : tree A),
    tree_postorder (tree_mirror t) = rev (tree_preorder t).
Definition T_preorder_mirror : Prop :=
  forall (A : Type) (t : tree A),
    tree_preorder (tree_mirror t) = rev (tree_postorder t).

(* --- In 性质 --- *)

Definition T_In_leaf : Prop :=
  forall (A : Type) (x : A), ~ tree_In x leaf.
Definition T_In_node : Prop :=
  forall (A : Type) (a : A) (l : tree A) (x : A) (r : tree A),
    tree_In a (node l x r) <-> x = a \/ tree_In a l \/ tree_In a r.
Definition T_In_mirror : Prop :=
  forall (A : Type) (a : A) (t : tree A),
    tree_In a (tree_mirror t) <-> tree_In a t.
Definition T_In_map : Prop :=
  forall (A B : Type) (f : A -> B) (a : A) (t : tree A),
    tree_In a t -> tree_In (f a) (tree_map f t).
Definition T_In_to_list : Prop :=
  forall (A : Type) (a : A) (t : tree A),
    tree_In a t <-> In a (tree_to_list t).
Definition T_In_preorder : Prop :=
  forall (A : Type) (a : A) (t : tree A),
    tree_In a t <-> In a (tree_preorder t).
Definition T_In_postorder : Prop :=
  forall (A : Type) (a : A) (t : tree A),
    tree_In a t <-> In a (tree_postorder t).

(* --- count 性质 --- *)

Definition T_count_leaf : Prop :=
  forall (A : Type) (p : A -> bool), tree_count p leaf = 0.
Definition T_count_node : Prop :=
  forall (A : Type) (p : A -> bool) (l : tree A) (x : A) (r : tree A),
    tree_count p (node l x r) =
      (if p x then 1 else 0) + tree_count p l + tree_count p r.
Definition T_count_le_size : Prop :=
  forall (A : Type) (p : A -> bool) (t : tree A),
    tree_count p t <= tree_size t.
Definition T_count_mirror : Prop :=
  forall (A : Type) (p : A -> bool) (t : tree A),
    tree_count p (tree_mirror t) = tree_count p t.
Definition T_count_map : Prop :=
  forall (A B : Type) (f : A -> B) (p : B -> bool) (t : tree A),
    tree_count p (tree_map f t) =
      tree_count (fun x : A => p (f x)) t.

(* --- 高度与大小的关系（较难） --- *)

Definition T_height_le_size : Prop :=
  forall (A : Type) (t : tree A), tree_height t <= tree_size t.
Definition T_size_lt_pow_height : Prop :=
  forall (A : Type) (t : tree A),
    tree_size t < Nat.pow 2 (tree_height t) + 1.
Definition T_height_le_succ_size : Prop :=
  forall (A : Type) (t : tree A), tree_height t <= S (tree_size t).
