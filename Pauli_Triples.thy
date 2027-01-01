theory Pauli_Triples
  imports Isometry_Pairs
begin

section \<open>Pairs and triples in Pauli coordinates\<close>

text \<open>A Hermitian $2\times2$ matrix is $s+n\cdot\sigma$ with $s\in\mathbb R$ and
$n=(a,b,c)\in\mathbb R^3$.  Its determinant is $s^2-|n|^2$.  In the paper the products of the
isometries are written as $(s/\sqrt3+n\cdot\sigma)/\sqrt3$.  Here $s$ and $n$ are scaled so that no
square roots occur: the paper's $s$ is $3s$, and the paper's $n$ is $\sqrt3\,n$.\<close>

definition pauli_form :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex ^ 2 ^ 2" where
  "pauli_form s a b c = (\<chi> i j. if i = 1 then (if j = 1 then Complex (s + c) 0 else Complex a (- b))
     else (if j = 1 then Complex a b else Complex (s - c) 0))"

lemma pauli_form_entries [simp]:
  "pauli_form s a b c $ 1 $ 1 = Complex (s + c) 0" "pauli_form s a b c $ 1 $ 2 = Complex a (- b)"
  "pauli_form s a b c $ 2 $ 1 = Complex a b" "pauli_form s a b c $ 2 $ 2 = Complex (s - c) 0"
  by (simp_all add: pauli_form_def)

lemma matrix_eq_2: "(A :: complex ^ 2 ^ 2) = B \<longleftrightarrow>
    A $ 1 $ 1 = B $ 1 $ 1 \<and> A $ 1 $ 2 = B $ 1 $ 2 \<and> A $ 2 $ 1 = B $ 2 $ 1 \<and> A $ 2 $ 2 = B $ 2 $ 2"
  by (auto simp: vec_eq_iff forall_2)

lemma mult_entry_2: "((A :: complex ^ 2 ^ 2) ** B) $ i $ j = A $ i $ 1 * B $ 1 $ j + A $ i $ 2 * B $ 2 $ j"
  by (simp add: matrix_matrix_mult_def sum_2)

text \<open>The matrices $P$ and $Q$ of the pair $(V_1,V_2)$ with $V_1^*V_2=Z=s+n\cdot\sigma$ and
$\det Z=-\frac13$.\<close>

lemma pauli_pair_inverse:
  fixes s a b c :: real
  assumes n: "a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / 3 + s\<^sup>2"
  defines "Z \<equiv> pauli_form s a b c"
      and "P \<equiv> pauli_form (2 / 3 - 2 * s\<^sup>2) (2 * s * a) (2 * s * b) (2 * s * c)"
      and "Q \<equiv> pauli_form (- 4 / 3 * s) (- 2 / 3 * a) (- 2 / 3 * b) (- 2 / 3 * c)"
  shows "P + Z ** Q = mat (complex_of_real (4 / 9 - 4 * s\<^sup>2))" and "Q + Z ** P = 0"
proof -
  have c2: "c * c = 1 / 3 + s * s - a * a - b * b" using n by (simp add: power2_eq_square)
  have c3: "c * (c * x) = (1 / 3 + s * s - a * a - b * b) * x" for x using c2 by (metis mult.assoc)
  show "P + Z ** Q = mat (complex_of_real (4 / 9 - 4 * s\<^sup>2))"
    unfolding matrix_eq_2 Z_def P_def Q_def
    by (simp add: mult_entry_2 mat_def complex_eq_iff power2_eq_square algebra_simps add_divide_distrib diff_divide_distrib c2 c3)
  show "Q + Z ** P = 0"
    unfolding matrix_eq_2 Z_def P_def Q_def
    by (simp add: mult_entry_2 complex_eq_iff power2_eq_square algebra_simps add_divide_distrib diff_divide_distrib c2 c3)
qed

text \<open>The matrix identity for a third plane, with the phase $e=\kappa-i\eta$.  The scalar part
and the three components of the vector part are real polynomial equations.\<close>

lemma pauli_triple_identity:
  fixes s1 s2 s3 a1 a2 a3 b1 b2 b3 c1 c2 c3 \<kappa> \<eta> :: real
  assumes n1: "a1\<^sup>2 + b1\<^sup>2 + c1\<^sup>2 = 1 / 3 + s1\<^sup>2" and n2: "a2\<^sup>2 + b2\<^sup>2 + c2\<^sup>2 = 1 / 3 + s2\<^sup>2"
    and M: "\<And>i j. (Z2 ** P ** Z2 + Z1 ** P ** Z1) $ i $ j + Complex \<kappa> (- \<eta>) * (Z1 ** Q ** Z2) $ i $ j
        + Complex \<kappa> \<eta> * (Z2 ** Q ** Z1) $ i $ j = mat (complex_of_real (4 / 9 - 4 * s3\<^sup>2)) $ i $ j"
    and Z: "Z1 = pauli_form s1 a1 b1 c1" "Z2 = pauli_form s2 a2 b2 c2"
    and P: "P = pauli_form (2 / 3 - 2 * s3\<^sup>2) (2 * s3 * a3) (2 * s3 * b3) (2 * s3 * c3)"
    and Q: "Q = pauli_form (- 4 / 3 * s3) (- 2 / 3 * a3) (- 2 / 3 * b3) (- 2 / 3 * c3)"
  defines "m1 \<equiv> 3 * (a2 * a3 + b2 * b3 + c2 * c3 - s2 * s3)"
      and "m2 \<equiv> 3 * (a3 * a1 + b3 * b1 + c3 * c1 - s3 * s1)"
      and "m3 \<equiv> 3 * (a1 * a2 + b1 * b2 + c1 * c2 - s1 * s2)"
  defines "q1 \<equiv> m1 - \<kappa> * (3 * s1)" and "q2 \<equiv> m2 - \<kappa> * (3 * s2)"
      and "r1 \<equiv> 3 * s1 - \<kappa> * m1" and "r2 \<equiv> 3 * s2 - \<kappa> * m2" and "r3 \<equiv> 3 * s3 - \<kappa> * m3"
  shows "s1 * r1 + s2 * r2 + s3 * r3 + s3 * (r3 + 3 * s1 * q2 + 3 * s2 * q1)
           + 3 * \<eta> * (a1 * (b2 * c3 - c2 * b3) + b1 * (c2 * a3 - a2 * c3) + c1 * (a2 * b3 - b2 * a3)) = 0"
    and "(r1 + 3 * s3 * q2) * a1 + (r2 + 3 * s3 * q1) * a2 - r3 * a3
           + 3 * \<eta> * (s1 * (b2 * c3 - c2 * b3) + s2 * (b3 * c1 - c3 * b1) - 2 * s3 * (b1 * c2 - c1 * b2)) = 0"
    and "(r1 + 3 * s3 * q2) * b1 + (r2 + 3 * s3 * q1) * b2 - r3 * b3
           + 3 * \<eta> * (s1 * (c2 * a3 - a2 * c3) + s2 * (c3 * a1 - a3 * c1) - 2 * s3 * (c1 * a2 - a1 * c2)) = 0"
    and "(r1 + 3 * s3 * q2) * c1 + (r2 + 3 * s3 * q1) * c2 - r3 * c3
           + 3 * \<eta> * (s1 * (a2 * b3 - b2 * a3) + s2 * (a3 * b1 - b3 * a1) - 2 * s3 * (a1 * b2 - b1 * a2)) = 0"
proof -
  define E where "E = (\<lambda>i j. (Z2 ** P ** Z2 + Z1 ** P ** Z1) $ i $ j
      + Complex \<kappa> (- \<eta>) * (Z1 ** Q ** Z2) $ i $ j + Complex \<kappa> \<eta> * (Z2 ** Q ** Z1) $ i $ j)"
  have h: "Re (E 1 1) + Re (E 2 2) = 2 * (4 / 9 - 4 * s3\<^sup>2)" "Re (E 1 1) - Re (E 2 2) = 0"
    "Re (E 2 1) = 0" "Im (E 2 1) = 0"
    unfolding E_def M by (simp_all add: mat_def)
  let ?n1 = "a1\<^sup>2 + b1\<^sup>2 + c1\<^sup>2 - (1 / 3 + s1\<^sup>2)" and ?n2 = "a2\<^sup>2 + b2\<^sup>2 + c2\<^sup>2 - (1 / 3 + s2\<^sup>2)"
  have z: "?n1 = 0" "?n2 = 0" using n1 n2 by simp_all
  note expand = E_def Z P Q mult_entry_2 vector_add_component plus_complex.simps times_complex.simps
    pauli_form_entries complex.sel m1_def m2_def m3_def q1_def q2_def r1_def r2_def r3_def
  have "8 / 27 * (s1 * r1 + s2 * r2 + s3 * r3 + s3 * (r3 + 3 * s1 * q2 + 3 * s2 * q1)
           + 3 * \<eta> * (a1 * (b2 * c3 - c2 * b3) + b1 * (c2 * a3 - a2 * c3) + c1 * (a2 * b3 - b2 * a3))) * 3
      = (Re (E 1 1) + Re (E 2 2) - 2 * (4 / 9 - 4 * s3\<^sup>2))
        + 4 / 3 * (3 * s3\<^sup>2 - 1) * ?n1 + 4 / 3 * (3 * s3\<^sup>2 - 1) * ?n2"
    unfolding expand by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  thus "s1 * r1 + s2 * r2 + s3 * r3 + s3 * (r3 + 3 * s1 * q2 + 3 * s2 * q1)
           + 3 * \<eta> * (a1 * (b2 * c3 - c2 * b3) + b1 * (c2 * a3 - a2 * c3) + c1 * (a2 * b3 - b2 * a3)) = 0"
    unfolding z h by simp
  have "4 / 9 * ((r1 + 3 * s3 * q2) * a1 + (r2 + 3 * s3 * q1) * a2 - r3 * a3
           + 3 * \<eta> * (s1 * (b2 * c3 - c2 * b3) + s2 * (b3 * c1 - c3 * b1) - 2 * s3 * (b1 * c2 - c1 * b2)))
      = Re (E 2 1) + 2 * a3 * s3 * ?n1 + 2 * a3 * s3 * ?n2"
    unfolding expand by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  thus "(r1 + 3 * s3 * q2) * a1 + (r2 + 3 * s3 * q1) * a2 - r3 * a3
           + 3 * \<eta> * (s1 * (b2 * c3 - c2 * b3) + s2 * (b3 * c1 - c3 * b1) - 2 * s3 * (b1 * c2 - c1 * b2)) = 0"
    unfolding z h by simp
  have "4 / 9 * ((r1 + 3 * s3 * q2) * b1 + (r2 + 3 * s3 * q1) * b2 - r3 * b3
           + 3 * \<eta> * (s1 * (c2 * a3 - a2 * c3) + s2 * (c3 * a1 - a3 * c1) - 2 * s3 * (c1 * a2 - a1 * c2)))
      = Im (E 2 1) + 2 * b3 * s3 * ?n1 + 2 * b3 * s3 * ?n2"
    unfolding expand by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  thus "(r1 + 3 * s3 * q2) * b1 + (r2 + 3 * s3 * q1) * b2 - r3 * b3
           + 3 * \<eta> * (s1 * (c2 * a3 - a2 * c3) + s2 * (c3 * a1 - a3 * c1) - 2 * s3 * (c1 * a2 - a1 * c2)) = 0"
    unfolding z h by simp
  have "8 / 9 * ((r1 + 3 * s3 * q2) * c1 + (r2 + 3 * s3 * q1) * c2 - r3 * c3
           + 3 * \<eta> * (s1 * (a2 * b3 - b2 * a3) + s2 * (a3 * b1 - b3 * a1) - 2 * s3 * (a1 * b2 - b1 * a2)))
      = (Re (E 1 1) - Re (E 2 2)) + 4 * c3 * s3 * ?n1 + 4 * c3 * s3 * ?n2"
    unfolding expand by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  thus "(r1 + 3 * s3 * q2) * c1 + (r2 + 3 * s3 * q1) * c2 - r3 * c3
           + 3 * \<eta> * (s1 * (a2 * b3 - b2 * a3) + s2 * (a3 * b1 - b3 * a1) - 2 * s3 * (a1 * b2 - b1 * a2)) = 0"
    unfolding z h by simp
qed

end
