theory Contraction
  imports Axis_System_Of_Plane
begin

section \<open>Contraction with a vector\<close>

text \<open>A vector $z\in\mathbb C^4$ gives the Hermitian form
$\langle\iota_z x,\iota_z y\rangle$ on $\mathbb C^6$, where $\iota_z$ is the contraction with $z$,
$\iota_z(c_1\wedge c_2)=c_1\langle z,c_2\rangle-c_2\langle z,c_1\rangle$.  Twice this form has the matrix
$|z|^2+i\,\mathtt{rot}(z)$, and the matrix \<open>rot z\<close> is real and antisymmetric.\<close>

definition vec6 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a ^ 6" where
  "vec6 a b c d e f = (\<chi> j. if j = 1 then a else if j = 2 then b else if j = 3 then c else if j = 4 then d else if j = 5 then e else f)"

lemma vec6_entries: "vec6 a b c d e f $ 1 = a" "vec6 a b c d e f $ 2 = b" "vec6 a b c d e f $ 3 = c"
  "vec6 a b c d e f $ 4 = d" "vec6 a b c d e f $ 5 = e" "vec6 a b c d e f $ 6 = f"
  by (simp_all add: vec6_def)

lemma forall_6: "(\<forall>x :: 6. Q x) \<longleftrightarrow> Q 1 \<and> Q 2 \<and> Q 3 \<and> Q 4 \<and> Q 5 \<and> Q 6"
  using exhaust_6 by metis

definition rot :: "complex ^ 4 \<Rightarrow> complex ^ 6 ^ 6" where
  "rot z = vec6
     (vec6 (0) ((cnj (z $ 1) * z $ 1) + (cnj (z $ 2) * z $ 2) - (cnj (z $ 3) * z $ 3) - (cnj (z $ 4) * z $ 4)) (\<i> * (cnj (z $ 1) * z $ 4) + \<i> * (cnj (z $ 2) * z $ 3) - \<i> * (cnj (z $ 3) * z $ 2) - \<i> * (cnj (z $ 4) * z $ 1)) ((cnj (z $ 2) * z $ 3) + (cnj (z $ 3) * z $ 2) - (cnj (z $ 1) * z $ 4) - (cnj (z $ 4) * z $ 1)) (\<i> * (cnj (z $ 2) * z $ 4) + \<i> * (cnj (z $ 3) * z $ 1) - \<i> * (cnj (z $ 1) * z $ 3) - \<i> * (cnj (z $ 4) * z $ 2)) ((cnj (z $ 1) * z $ 3) + (cnj (z $ 2) * z $ 4) + (cnj (z $ 3) * z $ 1) + (cnj (z $ 4) * z $ 2)))
     (vec6 ((cnj (z $ 3) * z $ 3) + (cnj (z $ 4) * z $ 4) - (cnj (z $ 1) * z $ 1) - (cnj (z $ 2) * z $ 2)) (0) (- (cnj (z $ 1) * z $ 4) - (cnj (z $ 2) * z $ 3) - (cnj (z $ 3) * z $ 2) - (cnj (z $ 4) * z $ 1)) (\<i> * (cnj (z $ 2) * z $ 3) + \<i> * (cnj (z $ 4) * z $ 1) - \<i> * (cnj (z $ 1) * z $ 4) - \<i> * (cnj (z $ 3) * z $ 2)) ((cnj (z $ 1) * z $ 3) + (cnj (z $ 3) * z $ 1) - (cnj (z $ 2) * z $ 4) - (cnj (z $ 4) * z $ 2)) (\<i> * (cnj (z $ 1) * z $ 3) + \<i> * (cnj (z $ 2) * z $ 4) - \<i> * (cnj (z $ 3) * z $ 1) - \<i> * (cnj (z $ 4) * z $ 2)))
     (vec6 (\<i> * (cnj (z $ 3) * z $ 2) + \<i> * (cnj (z $ 4) * z $ 1) - \<i> * (cnj (z $ 1) * z $ 4) - \<i> * (cnj (z $ 2) * z $ 3)) ((cnj (z $ 1) * z $ 4) + (cnj (z $ 2) * z $ 3) + (cnj (z $ 3) * z $ 2) + (cnj (z $ 4) * z $ 1)) (0) ((cnj (z $ 1) * z $ 1) + (cnj (z $ 3) * z $ 3) - (cnj (z $ 2) * z $ 2) - (cnj (z $ 4) * z $ 4)) (\<i> * (cnj (z $ 1) * z $ 2) + \<i> * (cnj (z $ 3) * z $ 4) - \<i> * (cnj (z $ 2) * z $ 1) - \<i> * (cnj (z $ 4) * z $ 3)) ((cnj (z $ 3) * z $ 4) + (cnj (z $ 4) * z $ 3) - (cnj (z $ 1) * z $ 2) - (cnj (z $ 2) * z $ 1)))
     (vec6 ((cnj (z $ 1) * z $ 4) + (cnj (z $ 4) * z $ 1) - (cnj (z $ 2) * z $ 3) - (cnj (z $ 3) * z $ 2)) (\<i> * (cnj (z $ 1) * z $ 4) + \<i> * (cnj (z $ 3) * z $ 2) - \<i> * (cnj (z $ 2) * z $ 3) - \<i> * (cnj (z $ 4) * z $ 1)) ((cnj (z $ 2) * z $ 2) + (cnj (z $ 4) * z $ 4) - (cnj (z $ 1) * z $ 1) - (cnj (z $ 3) * z $ 3)) (0) (- (cnj (z $ 1) * z $ 2) - (cnj (z $ 2) * z $ 1) - (cnj (z $ 3) * z $ 4) - (cnj (z $ 4) * z $ 3)) (\<i> * (cnj (z $ 2) * z $ 1) + \<i> * (cnj (z $ 3) * z $ 4) - \<i> * (cnj (z $ 1) * z $ 2) - \<i> * (cnj (z $ 4) * z $ 3)))
     (vec6 (\<i> * (cnj (z $ 1) * z $ 3) + \<i> * (cnj (z $ 4) * z $ 2) - \<i> * (cnj (z $ 2) * z $ 4) - \<i> * (cnj (z $ 3) * z $ 1)) ((cnj (z $ 2) * z $ 4) + (cnj (z $ 4) * z $ 2) - (cnj (z $ 1) * z $ 3) - (cnj (z $ 3) * z $ 1)) (\<i> * (cnj (z $ 2) * z $ 1) + \<i> * (cnj (z $ 4) * z $ 3) - \<i> * (cnj (z $ 1) * z $ 2) - \<i> * (cnj (z $ 3) * z $ 4)) ((cnj (z $ 1) * z $ 2) + (cnj (z $ 2) * z $ 1) + (cnj (z $ 3) * z $ 4) + (cnj (z $ 4) * z $ 3)) (0) ((cnj (z $ 1) * z $ 1) + (cnj (z $ 4) * z $ 4) - (cnj (z $ 2) * z $ 2) - (cnj (z $ 3) * z $ 3)))
     (vec6 (- (cnj (z $ 1) * z $ 3) - (cnj (z $ 2) * z $ 4) - (cnj (z $ 3) * z $ 1) - (cnj (z $ 4) * z $ 2)) (\<i> * (cnj (z $ 3) * z $ 1) + \<i> * (cnj (z $ 4) * z $ 2) - \<i> * (cnj (z $ 1) * z $ 3) - \<i> * (cnj (z $ 2) * z $ 4)) ((cnj (z $ 1) * z $ 2) + (cnj (z $ 2) * z $ 1) - (cnj (z $ 3) * z $ 4) - (cnj (z $ 4) * z $ 3)) (\<i> * (cnj (z $ 1) * z $ 2) + \<i> * (cnj (z $ 4) * z $ 3) - \<i> * (cnj (z $ 2) * z $ 1) - \<i> * (cnj (z $ 3) * z $ 4)) ((cnj (z $ 2) * z $ 2) + (cnj (z $ 3) * z $ 3) - (cnj (z $ 1) * z $ 1) - (cnj (z $ 4) * z $ 4)) (0))"

lemma rot_entries:
  "rot z $ 1 $ 1 = 0" "rot z $ 1 $ 2 = (cnj (z $ 1) * z $ 1) + (cnj (z $ 2) * z $ 2) - (cnj (z $ 3) * z $ 3) - (cnj (z $ 4) * z $ 4)" "rot z $ 1 $ 3 = \<i> * (cnj (z $ 1) * z $ 4) + \<i> * (cnj (z $ 2) * z $ 3) - \<i> * (cnj (z $ 3) * z $ 2) - \<i> * (cnj (z $ 4) * z $ 1)" "rot z $ 1 $ 4 = (cnj (z $ 2) * z $ 3) + (cnj (z $ 3) * z $ 2) - (cnj (z $ 1) * z $ 4) - (cnj (z $ 4) * z $ 1)" "rot z $ 1 $ 5 = \<i> * (cnj (z $ 2) * z $ 4) + \<i> * (cnj (z $ 3) * z $ 1) - \<i> * (cnj (z $ 1) * z $ 3) - \<i> * (cnj (z $ 4) * z $ 2)" "rot z $ 1 $ 6 = (cnj (z $ 1) * z $ 3) + (cnj (z $ 2) * z $ 4) + (cnj (z $ 3) * z $ 1) + (cnj (z $ 4) * z $ 2)"
  "rot z $ 2 $ 1 = (cnj (z $ 3) * z $ 3) + (cnj (z $ 4) * z $ 4) - (cnj (z $ 1) * z $ 1) - (cnj (z $ 2) * z $ 2)" "rot z $ 2 $ 2 = 0" "rot z $ 2 $ 3 = - (cnj (z $ 1) * z $ 4) - (cnj (z $ 2) * z $ 3) - (cnj (z $ 3) * z $ 2) - (cnj (z $ 4) * z $ 1)" "rot z $ 2 $ 4 = \<i> * (cnj (z $ 2) * z $ 3) + \<i> * (cnj (z $ 4) * z $ 1) - \<i> * (cnj (z $ 1) * z $ 4) - \<i> * (cnj (z $ 3) * z $ 2)" "rot z $ 2 $ 5 = (cnj (z $ 1) * z $ 3) + (cnj (z $ 3) * z $ 1) - (cnj (z $ 2) * z $ 4) - (cnj (z $ 4) * z $ 2)" "rot z $ 2 $ 6 = \<i> * (cnj (z $ 1) * z $ 3) + \<i> * (cnj (z $ 2) * z $ 4) - \<i> * (cnj (z $ 3) * z $ 1) - \<i> * (cnj (z $ 4) * z $ 2)"
  "rot z $ 3 $ 1 = \<i> * (cnj (z $ 3) * z $ 2) + \<i> * (cnj (z $ 4) * z $ 1) - \<i> * (cnj (z $ 1) * z $ 4) - \<i> * (cnj (z $ 2) * z $ 3)" "rot z $ 3 $ 2 = (cnj (z $ 1) * z $ 4) + (cnj (z $ 2) * z $ 3) + (cnj (z $ 3) * z $ 2) + (cnj (z $ 4) * z $ 1)" "rot z $ 3 $ 3 = 0" "rot z $ 3 $ 4 = (cnj (z $ 1) * z $ 1) + (cnj (z $ 3) * z $ 3) - (cnj (z $ 2) * z $ 2) - (cnj (z $ 4) * z $ 4)" "rot z $ 3 $ 5 = \<i> * (cnj (z $ 1) * z $ 2) + \<i> * (cnj (z $ 3) * z $ 4) - \<i> * (cnj (z $ 2) * z $ 1) - \<i> * (cnj (z $ 4) * z $ 3)" "rot z $ 3 $ 6 = (cnj (z $ 3) * z $ 4) + (cnj (z $ 4) * z $ 3) - (cnj (z $ 1) * z $ 2) - (cnj (z $ 2) * z $ 1)"
  "rot z $ 4 $ 1 = (cnj (z $ 1) * z $ 4) + (cnj (z $ 4) * z $ 1) - (cnj (z $ 2) * z $ 3) - (cnj (z $ 3) * z $ 2)" "rot z $ 4 $ 2 = \<i> * (cnj (z $ 1) * z $ 4) + \<i> * (cnj (z $ 3) * z $ 2) - \<i> * (cnj (z $ 2) * z $ 3) - \<i> * (cnj (z $ 4) * z $ 1)" "rot z $ 4 $ 3 = (cnj (z $ 2) * z $ 2) + (cnj (z $ 4) * z $ 4) - (cnj (z $ 1) * z $ 1) - (cnj (z $ 3) * z $ 3)" "rot z $ 4 $ 4 = 0" "rot z $ 4 $ 5 = - (cnj (z $ 1) * z $ 2) - (cnj (z $ 2) * z $ 1) - (cnj (z $ 3) * z $ 4) - (cnj (z $ 4) * z $ 3)" "rot z $ 4 $ 6 = \<i> * (cnj (z $ 2) * z $ 1) + \<i> * (cnj (z $ 3) * z $ 4) - \<i> * (cnj (z $ 1) * z $ 2) - \<i> * (cnj (z $ 4) * z $ 3)"
  "rot z $ 5 $ 1 = \<i> * (cnj (z $ 1) * z $ 3) + \<i> * (cnj (z $ 4) * z $ 2) - \<i> * (cnj (z $ 2) * z $ 4) - \<i> * (cnj (z $ 3) * z $ 1)" "rot z $ 5 $ 2 = (cnj (z $ 2) * z $ 4) + (cnj (z $ 4) * z $ 2) - (cnj (z $ 1) * z $ 3) - (cnj (z $ 3) * z $ 1)" "rot z $ 5 $ 3 = \<i> * (cnj (z $ 2) * z $ 1) + \<i> * (cnj (z $ 4) * z $ 3) - \<i> * (cnj (z $ 1) * z $ 2) - \<i> * (cnj (z $ 3) * z $ 4)" "rot z $ 5 $ 4 = (cnj (z $ 1) * z $ 2) + (cnj (z $ 2) * z $ 1) + (cnj (z $ 3) * z $ 4) + (cnj (z $ 4) * z $ 3)" "rot z $ 5 $ 5 = 0" "rot z $ 5 $ 6 = (cnj (z $ 1) * z $ 1) + (cnj (z $ 4) * z $ 4) - (cnj (z $ 2) * z $ 2) - (cnj (z $ 3) * z $ 3)"
  "rot z $ 6 $ 1 = - (cnj (z $ 1) * z $ 3) - (cnj (z $ 2) * z $ 4) - (cnj (z $ 3) * z $ 1) - (cnj (z $ 4) * z $ 2)" "rot z $ 6 $ 2 = \<i> * (cnj (z $ 3) * z $ 1) + \<i> * (cnj (z $ 4) * z $ 2) - \<i> * (cnj (z $ 1) * z $ 3) - \<i> * (cnj (z $ 2) * z $ 4)" "rot z $ 6 $ 3 = (cnj (z $ 1) * z $ 2) + (cnj (z $ 2) * z $ 1) - (cnj (z $ 3) * z $ 4) - (cnj (z $ 4) * z $ 3)" "rot z $ 6 $ 4 = \<i> * (cnj (z $ 1) * z $ 2) + \<i> * (cnj (z $ 4) * z $ 3) - \<i> * (cnj (z $ 2) * z $ 1) - \<i> * (cnj (z $ 3) * z $ 4)" "rot z $ 6 $ 5 = (cnj (z $ 2) * z $ 2) + (cnj (z $ 3) * z $ 3) - (cnj (z $ 1) * z $ 1) - (cnj (z $ 4) * z $ 4)" "rot z $ 6 $ 6 = 0"
  by (simp_all add: rot_def vec6_entries)

lemma rot_antisymmetric: "rot z $ j $ k = - rot z $ k $ j"
proof -
  have "\<forall>j k. rot z $ j $ k = - rot z $ k $ j" unfolding forall_6 rot_entries by (intro conjI) algebra+
  thus ?thesis by blast
qed

lemma rot_real: "cnj (rot z $ j $ k) = rot z $ j $ k"
proof -
  have "\<forall>j k. cnj (rot z $ j $ k) = rot z $ j $ k"
    unfolding forall_6 rot_entries complex_cnj_add complex_cnj_diff complex_cnj_minus complex_cnj_mult complex_cnj_cnj complex_cnj_i complex_cnj_zero
    by (intro conjI; (rule refl | algebra))
  thus ?thesis by blast
qed

lemma rot_square: "(\<Sum>l\<in>UNIV. rot z $ j $ l * rot z $ k $ l) = (if j = k then (cinner z z)\<^sup>2 else 0)"
proof -
  have "\<forall>j k. (\<Sum>l\<in>UNIV. rot z $ j $ l * rot z $ k $ l) = (if j = k then (cinner z z)\<^sup>2 else 0)"
    unfolding forall_6 sum_6 rot_entries cinner_def sum_4
    by (intro conjI; simp add: power2_eq_square algebra_simps)
  thus ?thesis by blast
qed

lemma rot_mixed:
  fixes y z :: "complex ^ 4"
  defines "w \<equiv> wedge (\<chi> a b. if b = 1 then z $ a else y $ a)"
  shows "(\<Sum>l\<in>UNIV. rot z $ j $ l * rot y $ k $ l + rot z $ k $ l * rot y $ j $ l)
    = (if j = k then 2 * (2 * (cinner z y * cinner y z) - cinner z z * cinner y y) else 0) + 4 * (w $ j * cnj (w $ k) + w $ k * cnj (w $ j))"
proof -
  define X where "X = vec6 (minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 1 2 + minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 3 4)
     (- \<i> * (minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 1 2 - minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 3 4))
     (minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 1 3 - minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 2 4)
     (- \<i> * (minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 1 3 + minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 2 4))
     (minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 1 4 + minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 2 3)
     (- \<i> * (minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 1 4 - minor2 (\<chi> a b. if b = 1 then z $ a else y $ a) 2 3))"
  have X: "X $ 1 = (z $ 1 * y $ 2 - y $ 1 * z $ 2) + (z $ 3 * y $ 4 - y $ 3 * z $ 4)" "X $ 2 = - \<i> * ((z $ 1 * y $ 2 - y $ 1 * z $ 2) - (z $ 3 * y $ 4 - y $ 3 * z $ 4))"
    "X $ 3 = (z $ 1 * y $ 3 - y $ 1 * z $ 3) - (z $ 2 * y $ 4 - y $ 2 * z $ 4)" "X $ 4 = - \<i> * ((z $ 1 * y $ 3 - y $ 1 * z $ 3) + (z $ 2 * y $ 4 - y $ 2 * z $ 4))"
    "X $ 5 = (z $ 1 * y $ 4 - y $ 1 * z $ 4) + (z $ 2 * y $ 3 - y $ 2 * z $ 3)" "X $ 6 = - \<i> * ((z $ 1 * y $ 4 - y $ 1 * z $ 4) - (z $ 2 * y $ 3 - y $ 2 * z $ 3))"
    unfolding X_def vec6_entries minor2_def by simp_all
  have "\<forall>j. w $ j = q2 * X $ j" unfolding forall_6 w_def X_def wedge_entries vec6_entries by (simp add: mult_ac)
  hence w: "4 * (w $ j * cnj (w $ k)) = 2 * (X $ j * cnj (X $ k))" for j k
  proof -
    have "4 * (w $ j * cnj (w $ k)) = 4 * (q2 * q2) * (X $ j * cnj (X $ k))"
      unfolding \<open>\<forall>j. w $ j = q2 * X $ j\<close>[rule_format] complex_cnj_mult q2(2) by (simp only: mult_ac)
    thus ?thesis unfolding q2(1) by simp
  qed
  have X': "X $ 2 = \<i> * (- ((z $ 1 * y $ 2 - y $ 1 * z $ 2) - (z $ 3 * y $ 4 - y $ 3 * z $ 4)))"
    "X $ 4 = \<i> * (- ((z $ 1 * y $ 3 - y $ 1 * z $ 3) + (z $ 2 * y $ 4 - y $ 2 * z $ 4)))"
    "X $ 6 = \<i> * (- ((z $ 1 * y $ 4 - y $ 1 * z $ 4) - (z $ 2 * y $ 3 - y $ 2 * z $ 3)))"
    unfolding X by algebra+
  have cn: "cnj (\<i> * - a) = \<i> * cnj a" "\<i> * a * (\<i> * b) = - (a * b)" for a b by (simp_all add: complex_eq_iff)
  have ne: "((1 :: 6) = 2) = False" "((1 :: 6) = 3) = False" "((1 :: 6) = 4) = False" "((1 :: 6) = 5) = False" "((1 :: 6) = 6) = False" "((2 :: 6) = 1) = False" "((2 :: 6) = 3) = False" "((2 :: 6) = 4) = False" "((2 :: 6) = 5) = False" "((2 :: 6) = 6) = False" "((3 :: 6) = 1) = False" "((3 :: 6) = 2) = False" "((3 :: 6) = 4) = False" "((3 :: 6) = 5) = False" "((3 :: 6) = 6) = False" "((4 :: 6) = 1) = False" "((4 :: 6) = 2) = False" "((4 :: 6) = 3) = False" "((4 :: 6) = 5) = False" "((4 :: 6) = 6) = False" "((5 :: 6) = 1) = False" "((5 :: 6) = 2) = False" "((5 :: 6) = 3) = False" "((5 :: 6) = 4) = False" "((5 :: 6) = 6) = False" "((6 :: 6) = 1) = False" "((6 :: 6) = 2) = False" "((6 :: 6) = 3) = False" "((6 :: 6) = 4) = False" "((6 :: 6) = 5) = False"
    by simp_all
  have R: "rot z $ 1 $ 1 = 0" "rot z $ 1 $ 2 = (cnj (z $ 1) * z $ 1) + (cnj (z $ 2) * z $ 2) - (cnj (z $ 3) * z $ 3) - (cnj (z $ 4) * z $ 4)" "rot z $ 1 $ 3 = \<i> * ((cnj (z $ 1) * z $ 4) + (cnj (z $ 2) * z $ 3) - (cnj (z $ 3) * z $ 2) - (cnj (z $ 4) * z $ 1))" "rot z $ 1 $ 4 = (cnj (z $ 2) * z $ 3) + (cnj (z $ 3) * z $ 2) - (cnj (z $ 1) * z $ 4) - (cnj (z $ 4) * z $ 1)" "rot z $ 1 $ 5 = \<i> * ((cnj (z $ 2) * z $ 4) + (cnj (z $ 3) * z $ 1) - (cnj (z $ 1) * z $ 3) - (cnj (z $ 4) * z $ 2))" "rot z $ 1 $ 6 = (cnj (z $ 1) * z $ 3) + (cnj (z $ 2) * z $ 4) + (cnj (z $ 3) * z $ 1) + (cnj (z $ 4) * z $ 2)"
    "rot z $ 2 $ 1 = (cnj (z $ 3) * z $ 3) + (cnj (z $ 4) * z $ 4) - (cnj (z $ 1) * z $ 1) - (cnj (z $ 2) * z $ 2)" "rot z $ 2 $ 2 = 0" "rot z $ 2 $ 3 = - (cnj (z $ 1) * z $ 4) - (cnj (z $ 2) * z $ 3) - (cnj (z $ 3) * z $ 2) - (cnj (z $ 4) * z $ 1)" "rot z $ 2 $ 4 = \<i> * ((cnj (z $ 2) * z $ 3) + (cnj (z $ 4) * z $ 1) - (cnj (z $ 1) * z $ 4) - (cnj (z $ 3) * z $ 2))" "rot z $ 2 $ 5 = (cnj (z $ 1) * z $ 3) + (cnj (z $ 3) * z $ 1) - (cnj (z $ 2) * z $ 4) - (cnj (z $ 4) * z $ 2)" "rot z $ 2 $ 6 = \<i> * ((cnj (z $ 1) * z $ 3) + (cnj (z $ 2) * z $ 4) - (cnj (z $ 3) * z $ 1) - (cnj (z $ 4) * z $ 2))"
    "rot z $ 3 $ 1 = \<i> * ((cnj (z $ 3) * z $ 2) + (cnj (z $ 4) * z $ 1) - (cnj (z $ 1) * z $ 4) - (cnj (z $ 2) * z $ 3))" "rot z $ 3 $ 2 = (cnj (z $ 1) * z $ 4) + (cnj (z $ 2) * z $ 3) + (cnj (z $ 3) * z $ 2) + (cnj (z $ 4) * z $ 1)" "rot z $ 3 $ 3 = 0" "rot z $ 3 $ 4 = (cnj (z $ 1) * z $ 1) + (cnj (z $ 3) * z $ 3) - (cnj (z $ 2) * z $ 2) - (cnj (z $ 4) * z $ 4)" "rot z $ 3 $ 5 = \<i> * ((cnj (z $ 1) * z $ 2) + (cnj (z $ 3) * z $ 4) - (cnj (z $ 2) * z $ 1) - (cnj (z $ 4) * z $ 3))" "rot z $ 3 $ 6 = (cnj (z $ 3) * z $ 4) + (cnj (z $ 4) * z $ 3) - (cnj (z $ 1) * z $ 2) - (cnj (z $ 2) * z $ 1)"
    "rot z $ 4 $ 1 = (cnj (z $ 1) * z $ 4) + (cnj (z $ 4) * z $ 1) - (cnj (z $ 2) * z $ 3) - (cnj (z $ 3) * z $ 2)" "rot z $ 4 $ 2 = \<i> * ((cnj (z $ 1) * z $ 4) + (cnj (z $ 3) * z $ 2) - (cnj (z $ 2) * z $ 3) - (cnj (z $ 4) * z $ 1))" "rot z $ 4 $ 3 = (cnj (z $ 2) * z $ 2) + (cnj (z $ 4) * z $ 4) - (cnj (z $ 1) * z $ 1) - (cnj (z $ 3) * z $ 3)" "rot z $ 4 $ 4 = 0" "rot z $ 4 $ 5 = - (cnj (z $ 1) * z $ 2) - (cnj (z $ 2) * z $ 1) - (cnj (z $ 3) * z $ 4) - (cnj (z $ 4) * z $ 3)" "rot z $ 4 $ 6 = \<i> * ((cnj (z $ 2) * z $ 1) + (cnj (z $ 3) * z $ 4) - (cnj (z $ 1) * z $ 2) - (cnj (z $ 4) * z $ 3))"
    "rot z $ 5 $ 1 = \<i> * ((cnj (z $ 1) * z $ 3) + (cnj (z $ 4) * z $ 2) - (cnj (z $ 2) * z $ 4) - (cnj (z $ 3) * z $ 1))" "rot z $ 5 $ 2 = (cnj (z $ 2) * z $ 4) + (cnj (z $ 4) * z $ 2) - (cnj (z $ 1) * z $ 3) - (cnj (z $ 3) * z $ 1)" "rot z $ 5 $ 3 = \<i> * ((cnj (z $ 2) * z $ 1) + (cnj (z $ 4) * z $ 3) - (cnj (z $ 1) * z $ 2) - (cnj (z $ 3) * z $ 4))" "rot z $ 5 $ 4 = (cnj (z $ 1) * z $ 2) + (cnj (z $ 2) * z $ 1) + (cnj (z $ 3) * z $ 4) + (cnj (z $ 4) * z $ 3)" "rot z $ 5 $ 5 = 0" "rot z $ 5 $ 6 = (cnj (z $ 1) * z $ 1) + (cnj (z $ 4) * z $ 4) - (cnj (z $ 2) * z $ 2) - (cnj (z $ 3) * z $ 3)"
    "rot z $ 6 $ 1 = - (cnj (z $ 1) * z $ 3) - (cnj (z $ 2) * z $ 4) - (cnj (z $ 3) * z $ 1) - (cnj (z $ 4) * z $ 2)" "rot z $ 6 $ 2 = \<i> * ((cnj (z $ 3) * z $ 1) + (cnj (z $ 4) * z $ 2) - (cnj (z $ 1) * z $ 3) - (cnj (z $ 2) * z $ 4))" "rot z $ 6 $ 3 = (cnj (z $ 1) * z $ 2) + (cnj (z $ 2) * z $ 1) - (cnj (z $ 3) * z $ 4) - (cnj (z $ 4) * z $ 3)" "rot z $ 6 $ 4 = \<i> * ((cnj (z $ 1) * z $ 2) + (cnj (z $ 4) * z $ 3) - (cnj (z $ 2) * z $ 1) - (cnj (z $ 3) * z $ 4))" "rot z $ 6 $ 5 = (cnj (z $ 2) * z $ 2) + (cnj (z $ 3) * z $ 3) - (cnj (z $ 1) * z $ 1) - (cnj (z $ 4) * z $ 4)" "rot z $ 6 $ 6 = 0" for z
    unfolding rot_entries by (rule refl | algebra)+
  have "\<forall>j k. (\<Sum>l\<in>UNIV. rot z $ j $ l * rot y $ k $ l + rot z $ k $ l * rot y $ j $ l)
    = (if j = k then 2 * (2 * (cinner z y * cinner y z) - cinner z z * cinner y y) else 0) + (2 * (X $ j * cnj (X $ k)) + 2 * (X $ k * cnj (X $ j)))"
    unfolding forall_6 sum_6 R cinner_def sum_4 X(1,3,5) X'
    unfolding cn ne simp_thms if_True if_False
    unfolding complex_cnj_add complex_cnj_diff complex_cnj_mult complex_cnj_cnj
    by (intro conjI) algebra+
  thus ?thesis unfolding distrib_left[of 4] w by blast
qed

definition contract :: "complex ^ 4 \<Rightarrow> complex ^ 2 ^ 4 \<Rightarrow> complex ^ 4" where
  "contract z V = (\<chi> a. V $ a $ 1 * (\<Sum>b\<in>UNIV. cnj (z $ b) * V $ b $ 2) - V $ a $ 2 * (\<Sum>b\<in>UNIV. cnj (z $ b) * V $ b $ 1))"

definition rot_form :: "complex ^ 4 \<Rightarrow> complex ^ 6 \<Rightarrow> complex ^ 6 \<Rightarrow> complex" where
  "rot_form z x y = (\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. cnj (x $ j) * y $ k * ((if j = k then cinner z z else 0) + \<i> * rot z $ j $ k))"

lemma rot_form_wedge: "rot_form z (wedge V) (wedge W) = 2 * cinner (contract z V) (contract z W)"
proof -
  have f: "rot_form z (wedge V) (wedge W) = (q2 * q2) *
     rot_form z (vec6 (minor2 V 1 2 + minor2 V 3 4) (- \<i> * (minor2 V 1 2 - minor2 V 3 4)) (minor2 V 1 3 - minor2 V 2 4) (- \<i> * (minor2 V 1 3 + minor2 V 2 4)) (minor2 V 1 4 + minor2 V 2 3) (- \<i> * (minor2 V 1 4 - minor2 V 2 3)))
       (vec6 (minor2 W 1 2 + minor2 W 3 4) (- \<i> * (minor2 W 1 2 - minor2 W 3 4)) (minor2 W 1 3 - minor2 W 2 4) (- \<i> * (minor2 W 1 3 + minor2 W 2 4)) (minor2 W 1 4 + minor2 W 2 3) (- \<i> * (minor2 W 1 4 - minor2 W 2 3)))"
    (is "_ = _ * rot_form z ?X ?Y")
  proof -
    have "\<forall>j. wedge V $ j = q2 * ?X $ j" "\<forall>j. wedge W $ j = q2 * ?Y $ j" unfolding forall_6 wedge_entries vec6_entries by (simp_all add: mult_ac)
    hence e: "wedge V $ j = q2 * ?X $ j" "wedge W $ j = q2 * ?Y $ j" for j by blast+
    show ?thesis unfolding rot_form_def e complex_cnj_mult q2(2) sum_distrib_left by (intro sum.cong[OF refl]) (simp only: mult_ac)
  qed
  have c: "contract z V $ 1 = minor2 V 1 2 * cnj (z $ 2) + minor2 V 1 3 * cnj (z $ 3) + minor2 V 1 4 * cnj (z $ 4)"
    "contract z V $ 2 = - minor2 V 1 2 * cnj (z $ 1) + minor2 V 2 3 * cnj (z $ 3) + minor2 V 2 4 * cnj (z $ 4)"
    "contract z V $ 3 = - minor2 V 1 3 * cnj (z $ 1) - minor2 V 2 3 * cnj (z $ 2) + minor2 V 3 4 * cnj (z $ 4)"
    "contract z V $ 4 = - minor2 V 1 4 * cnj (z $ 1) - minor2 V 2 4 * cnj (z $ 2) - minor2 V 3 4 * cnj (z $ 3)" for V
    unfolding contract_def vec_lambda_beta sum_4 minor2_def by algebra+
  show ?thesis
    unfolding f q2(1) unfolding rot_form_def sum_6 vec6_entries rot_entries cinner_def sum_4 c
      complex_cnj_add complex_cnj_diff complex_cnj_minus complex_cnj_mult complex_cnj_cnj complex_cnj_i
    by (simp add: algebra_simps)
qed

end
