theory Incompatible_Cycles
  imports Diagonal_Algebras Equal_Distances
begin

section \<open>Cyclic orders that do not fit together\<close>

lemma mover_cycle:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite"
  assumes K: "basis_on K y" and K': "basis_on K' y" and V: "\<And>v. v \<in> V \<Longrightarrow> unbiased_to K y v" "\<And>v. v \<in> V \<Longrightarrow> unbiased_to K' y v"
    and u: "cinner u u = 1" "u \<in> V" and v: "v \<in> V" and T: "tied K K' y u v c"
  defines "b \<equiv> \<lambda>m. matrix_power (mover K' y u v) m *v u"
  shows "j < CARD('d) \<Longrightarrow> k < CARD('d) \<Longrightarrow> cinner (b j) (b k) = (if j = k then 1 else 0)"
    and "\<exists>z. z \<noteq> 0 \<and> b CARD('d) = z *s u"
    and "w \<in> V \<Longrightarrow> \<exists>l < CARD('d). \<exists>\<beta>. w = \<beta> *s b l"
proof -
  let ?P = "mover K' y u v" and ?Q = "mover K y u v"
  note D = mover_diagonal[OF K, of u v] and D' = mover_diagonal[OF K', of u v]
  have U: "adj ?P ** ?P = mat 1" by (rule mover_unitary[OF K' V(2)[OF u(2)] V(2)[OF v]])
  have Q: "?Q *v w = c *s (?P *v w) + ((1 - c) * cinner u w) *s (?P *v u)" for w
    using T unfolding mover_moves[OF K' V(2)[OF u(2)]] tied_def by blast
  have c: "c \<noteq> 0" "c \<noteq> 1" using T unfolding tied_def by blast+
  have VP: "cinner w (matrix_power ?P m *v w) = trace (matrix_power ?P m) / CARD('d)" if "w \<in> V" for w m
    by (rule unbiased_form[OF K' diagonal_power[OF D'] V(2)[OF that]])
  have VQ: "cinner w (matrix_power ?Q m *v w) = trace (matrix_power ?Q m) / CARD('d)" if "w \<in> V" for w m
    by (rule unbiased_form[OF K diagonal_power[OF D] V(1)[OF that]])
  have sc: "matrix_power ?P CARD('d) *v w = z *s w" if "matrix_power ?P CARD('d) *v u = z *s u" for z w
  proof -
    have "matrix_power ?P CARD('d) = mscale z (mat 1)"
      by (rule diagonal_determined[OF K' diagonal_power[OF D'] diagonal_one V(2)[OF u(2)]]) (simp add: that mscale_vector)
    thus ?thesis by (simp add: mscale_vector)
  qed
  note W = weighted_cycle[OF U u c Q VP VQ sc]
  show "j < CARD('d) \<Longrightarrow> k < CARD('d) \<Longrightarrow> cinner (b j) (b k) = (if j = k then 1 else 0)" unfolding b_def by (rule W(1))
  show "\<exists>z. z \<noteq> 0 \<and> b CARD('d) = z *s u" unfolding b_def by (rule W(2))
  show "w \<in> V \<Longrightarrow> \<exists>l < CARD('d). \<exists>\<beta>. w = \<beta> *s b l" unfolding b_def by (rule W(3))
qed

text \<open>The matrix $Q=P(cI+(1-c)uu^*)$ multiplies by $c$ along the cycle, except at $u$.\<close>

lemma tied_steps:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite"
  assumes K': "basis_on K' y" "unbiased_to K' y u" and T: "tied K K' y u v c" and u: "cinner u u = 1"
  defines "b \<equiv> \<lambda>m. matrix_power (mover K' y u v) m *v u" and "Q \<equiv> mover K y u v"
  assumes orth: "\<And>j k. j < CARD('d) \<Longrightarrow> k < CARD('d) \<Longrightarrow> cinner (b j) (b k) = (if j = k then 1 else 0)"
  shows "b 0 = u" "b 1 = v" "Q *v b 0 = b 1" "0 < m \<Longrightarrow> m < CARD('d) \<Longrightarrow> Q *v b m = c *s b (Suc m)"
    "0 < m \<Longrightarrow> m + n \<le> CARD('d) \<Longrightarrow> matrix_power Q n *v b m = c ^ n *s b (m + n)"
proof -
  let ?P = "mover K' y u v"
  have Q: "Q *v w = c *s (?P *v w) + ((1 - c) * cinner u w) *s v" for w using T unfolding tied_def Q_def by blast
  have b: "?P *v b m = b (Suc m)" for m by (simp add: b_def matrix_vector_mul_assoc)
  show b0: "b 0 = u" by (simp add: b_def)
  have Pu: "?P *v u = v" by (rule mover_moves[OF K'])
  show b1: "b 1 = v" using b[of 0] unfolding b0 Pu by simp
  show "Q *v b 0 = b 1" unfolding Q b0 Pu u b1 by (simp add: vec.scale_left_distrib[symmetric])
  have st: "Q *v b m = c *s b (Suc m)" if "0 < m" "m < CARD('d)" for m
    unfolding Q b using orth[of 0 m] that by (simp add: b0)
  show "0 < m \<Longrightarrow> m < CARD('d) \<Longrightarrow> Q *v b m = c *s b (Suc m)" by (rule st)
  show "0 < m \<Longrightarrow> m + n \<le> CARD('d) \<Longrightarrow> matrix_power Q n *v b m = c ^ n *s b (m + n)"
  proof (induction n)
    case (Suc n)
    have "matrix_power Q (Suc n) *v b m = Q *v (c ^ n *s b (m + n))" using Suc by (simp add: matrix_vector_mul_assoc[symmetric])
    thus ?case using st[of "m + n"] Suc.prems by (simp add: matrix_vector_scale vec.scale_scale mult.commute)
  qed simp
qed

lemma cycle_period:
  fixes P :: "complex ^ 'd::finite ^ 'd" and u :: "complex ^ 'd"
  defines "b \<equiv> \<lambda>m. matrix_power P m *v u"
  assumes "b CARD('d) = z *s u"
  shows "b (CARD('d) + m) = z *s b m"
  using assms(2) unfolding b_def add.commute[of "CARD('d)" m] power_add_vector by (simp add: matrix_vector_scale)

text \<open>Three indices $i,p,q$ for which the matrices $e_i\mapsto e_p$ agree in two of the algebras.\<close>

theorem no_common_mover:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite"
  assumes K: "basis_on Ki y" "basis_on Kp y" "basis_on Kq y"
    and V: "\<And>v. v \<in> {ei, ep, eq} \<Longrightarrow> unbiased_to Ki y v \<and> unbiased_to Kp y v \<and> unbiased_to Kq y v"
    and e: "cinner ei ei = 1" "cinner ep ep = 1" "cinner eq eq = 1" "cinner ei ep = 0" "cinner ei eq = 0" "cinner eq ep = 0"
    and T: "tied Ki Kq y ei eq c" "tied Kp Kq y ep eq c'" and same: "mover Ki y ei ep = mover Kp y ei ep"
  shows False
proof -
  let ?d = "CARD('d)" and ?P = "mover Kq y ei eq" and ?Q = "mover Ki y ei eq" and ?X = "mover Kp y ep eq" and ?U = "mover Ki y ei ep"
  define b where "b m = matrix_power ?P m *v ei" for m
  have V1: "unbiased_to Ki y v" "unbiased_to Kp y v" "unbiased_to Kq y v" if "v \<in> {ei, ep, eq}" for v using V[OF that] by blast+
  note M = mover_cycle[where V = "{ei, ep, eq}", OF K(1,3) V1(1,3) e(1) _ _ T(1), folded b_def]
  have o: "cinner (b j) (b k) = (if j = k then 1 else 0)" if "j < ?d" "k < ?d" for j k by (rule M(1)) (use that in auto)
  obtain z where z: "z \<noteq> 0" "b ?d = z *s ei" using M(2) by blast
  obtain r \<beta> where r: "r < ?d" "ep = \<beta> *s b r" using M(3)[of ep] by blast
  note B = tied_steps[OF K(3) V1(3) T(1) e(1), folded b_def, OF _ o]
  have b0: "b 0 = ei" and b1: "b 1 = eq" and Q0: "?Q *v b 0 = b 1" using B(1-3) by simp_all
  have Qs: "0 < m \<Longrightarrow> m < ?d \<Longrightarrow> ?Q *v b m = c *s b (Suc m)" for m using B(4) by simp
  have Qn: "0 < m \<Longrightarrow> m + n \<le> ?d \<Longrightarrow> matrix_power ?Q n *v b m = c ^ n *s b (m + n)" for m n using B(5) by simp
  have per: "b (?d + m) = z *s b m" for m using cycle_period[of ?P ei z m] z(2) unfolding b_def by simp
  have \<beta>: "\<beta> \<noteq> 0" using e(2) r(2) by auto
  have d2: "1 < ?d"
  proof (rule ccontr)
    assume "\<not> 1 < ?d"
    hence "r = 0" using r(1) by simp
    thus False using e(1,4) \<beta> r(2) by (simp add: b0 cinner_scale_right)
  qed
  have r2: "2 \<le> r"
  proof -
    have "r \<noteq> 0"
    proof
      assume "r = 0" thus False using e(1,4) \<beta> r(2) by (simp add: b0 cinner_scale_right)
    qed
    moreover have "r \<noteq> 1"
    proof
      assume "r = 1" thus False using e(3,6) \<beta> r(2) b1 by (simp add: cinner_scale_right)
    qed
    ultimately show ?thesis by simp
  qed
  define l where "l = ?d + 1 - r"
  have l: "r + l = ?d + 1" "2 \<le> l" "l < ?d" using r(1) r2 by (auto simp: l_def)
  have c: "c \<noteq> 0" "c \<noteq> 1" "c' \<noteq> 0" using T unfolding tied_def by blast+
  have b2: "b 2 \<noteq> 0" using o[of 2 2] l by auto
  have comU: "?U *v (?Q *v w) = ?Q *v (?U *v w)" for w by (rule diagonal_commute[OF K(1) mover_diagonal[OF K(1)] mover_diagonal[OF K(1)]])
  have comUn: "?U *v (matrix_power ?Q n *v w) = matrix_power ?Q n *v (?U *v w)" for w n
    by (rule diagonal_commute[OF K(1) mover_diagonal[OF K(1)] diagonal_power[OF mover_diagonal[OF K(1)]]])
  have comX: "?U *v (?X *v w) = ?X *v (?U *v w)" for w unfolding same by (rule diagonal_commute[OF K(2) mover_diagonal[OF K(2)] mover_diagonal[OF K(2)]])
  have U0: "?U *v b 0 = \<beta> *s b r" unfolding b0 r(2)[symmetric] by (rule mover_moves[OF K(1) V1(1)]) simp
  have U1: "?U *v b 1 = (\<beta> * c) *s b (Suc r)"
    unfolding Q0[symmetric] comU U0 matrix_vector_scale using Qs[of r] r(1) r2 by (simp add: vec.scale_scale)
  have big: "matrix_power ?Q l *v b (Suc r) = (c ^ (l - 1) * z) *s b 2"
  proof -
    have "matrix_power ?Q l *v b (Suc r) = ?Q *v (?Q *v (matrix_power ?Q (l - 2) *v b (Suc r)))"
    proof -
      have "l = Suc (Suc (l - 2))" using l by simp
      hence "matrix_power ?Q l = matrix_power ?Q (Suc (Suc (l - 2)))" by simp
      thus ?thesis by (simp only: matrix_power.simps matrix_vector_mul_assoc)
    qed
    also have "matrix_power ?Q (l - 2) *v b (Suc r) = (c ^ (l - 2) * z) *s b 0"
      using Qn[of "Suc r" "l - 2"] l r2 per[of 0] by (simp add: vec.scale_scale)
    also have "?Q *v (?Q *v ((c ^ (l - 2) * z) *s b 0)) = (c ^ (l - 2) * z * c) *s b 2"
      unfolding matrix_vector_scale Q0 using Qs[of 1] d2 by (simp add: vec.scale_scale numeral_2_eq_2)
    also have "c ^ (l - 2) * z * c = c ^ (l - 1) * z"
    proof -
      have "l - 1 = Suc (l - 2)" using l by simp
      hence "c ^ (l - 1) = c * c ^ (l - 2)" by simp
      thus ?thesis by (simp add: mult_ac)
    qed
    finally show ?thesis .
  qed
  have first: "?U *v b (Suc l) = (\<beta> * z) *s b 2"
  proof -
    have "c ^ l *s (?U *v b (Suc l)) = ?U *v (matrix_power ?Q l *v b 1)" using Qn[of 1 l] l by (simp add: matrix_vector_scale)
    also have "\<dots> = (\<beta> * c * (c ^ (l - 1) * z)) *s b 2" unfolding comUn U1 matrix_vector_scale big vec.scale_scale ..
    also have "\<beta> * c * (c ^ (l - 1) * z) = c ^ l * (\<beta> * z)" using power_minus_mult[of l c] l by (simp add: mult_ac)
    finally have "c ^ l *s (?U *v b (Suc l)) = c ^ l *s ((\<beta> * z) *s b 2)" by (simp add: vec.scale_scale)
    hence "c ^ l = 0 \<or> ?U *v b (Suc l) = (\<beta> * z) *s b 2" by (simp only: vector_mul_lcancel)
    thus ?thesis using c by simp
  qed
  have pw: "matrix_power ?P l *v b m = b (l + m)" for m unfolding b_def power_add_vector ..
  have Y: "matrix_power ?P l = mscale (\<beta> * z) (mover Kq y ep eq)"
  proof (rule mover_unique[OF K(3) V1(3) diagonal_power[OF mover_diagonal[OF K(3)]]])
    have "matrix_power ?P l *v ep = \<beta> *s b (?d + 1)" unfolding r(2) matrix_vector_scale pw using l(1) by (simp add: add.commute)
    thus "matrix_power ?P l *v ep = (\<beta> * z) *s eq" unfolding per b1 by (simp add: vec.scale_scale)
  qed simp
  have X: "(\<beta> * z) *s (?X *v b m) = c' *s b (l + m)" if "cinner ep (b m) = 0" for m
  proof -
    have "?X *v b m = c' *s (mover Kq y ep eq *v b m)" using T(2) that unfolding tied_def by simp
    hence "(\<beta> * z) *s (?X *v b m) = c' *s (matrix_power ?P l *v b m)" unfolding Y mscale_vector by (simp add: vec.scale_scale mult_ac)
    thus ?thesis unfolding pw .
  qed
  have n1: "cinner ep (b 1) = 0" unfolding b1 by (rule cinner_zero_flip[OF e(6)])
  have n2: "cinner ep (b (Suc r)) = 0"
  proof (cases "Suc r = ?d")
    case True show ?thesis unfolding True z(2) cinner_scale_right cinner_zero_flip[OF e(4)] by simp
  next
    case False thus ?thesis using o[of r "Suc r"] r(1) unfolding r(2) cinner_scale_left by simp
  qed
  have "c' *s (?U *v b (Suc l)) = ?U *v ((\<beta> * z) *s (?X *v b 1))" unfolding X[OF n1] by (simp add: matrix_vector_scale)
  also have "\<dots> = (\<beta> * c) *s ((\<beta> * z) *s (?X *v b (Suc r)))" unfolding matrix_vector_scale comX U1 by (simp add: vec.scale_scale mult_ac)
  also have "\<dots> = (\<beta> * c * c') *s b (?d + 2)" unfolding X[OF n2] using l(1) by (simp add: vec.scale_scale add.commute)
  also have "\<dots> = c' *s ((\<beta> * c * z) *s b 2)" unfolding per by (simp add: vec.scale_scale mult_ac)
  finally have "(\<beta> * z) *s b 2 = (\<beta> * c * z) *s b 2" unfolding first using c(3) by simp
  hence "\<beta> * z = \<beta> * c * z" using b2 by (simp only: vec.scale_cancel_right) simp
  thus False using \<beta> z(1) c(2) by simp
qed

text \<open>If all pairs are tied, then the three relations for the indices $q$, $i$, and the last vector of the cycle do not fit.\<close>

text \<open>The two matrices that map $u$ to $v$ agree up to a factor on $u^\perp$; here the factor may be $1$.\<close>

definition agree_off :: "'k set \<Rightarrow> 'k set \<Rightarrow> ('k \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> complex \<Rightarrow> bool" where
  "agree_off K K' y u v c \<longleftrightarrow> c \<noteq> 0 \<and> (\<forall>w. mover K y u v *v w = c *s (mover K' y u v *v w) + ((1 - c) * cinner u w) *s v)"

lemma tied_iff_agree_off: "tied K K' y u v c \<longleftrightarrow> agree_off K K' y u v c \<and> c \<noteq> 1"
  unfolding tied_def agree_off_def by blast

text \<open>The pair $(i,q)$ is tied with $c\neq1$. For the other pairs $c=1$ is allowed.\<close>

lemma tied_pair_impossible:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes d: "4 \<le> CARD('d)" and K: "\<And>i. basis_on (K i) y" and V: "\<And>i p. unbiased_to (K i) y (e p)"
    and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)" and c: "tied (K i) (K q) y (e i) (e q) c"
    and T: "\<And>p r. p \<noteq> r \<Longrightarrow> \<exists>c. agree_off (K p) (K r) y (e p) (e r) c"
  shows False
proof -
  let ?d = "CARD('d)"
  let ?P = "mover (K q) y (e i) (e q)" and ?Q = "mover (K i) y (e i) (e q)"
  define b where "b m = matrix_power ?P m *v e i" for m
  have VV: "v \<in> range e \<Longrightarrow> unbiased_to (K i) y v" for v i using V by blast
  note M = mover_cycle[where V = "range e", OF K K VV VV _ rangeI rangeI c, folded b_def]
  have o: "cinner (b j) (b k) = (if j = k then 1 else 0)" if "j < ?d" "k < ?d" for j k by (rule M(1)) (use that e in auto)
  obtain z where z: "z \<noteq> 0" "b ?d = z *s e i" using M(2) e by auto
  have ex: "\<exists>l < ?d. \<exists>\<beta>. e p = \<beta> *s b l" for p using M(3)[of "e p"] e by auto
  note B = tied_steps[OF K V c, folded b_def, OF _ o]
  have b0: "b 0 = e i" and b1: "b 1 = e q" and Q0: "?Q *v b 0 = b 1" using B(1-3) e by simp_all
  have Qs: "0 < m \<Longrightarrow> m < ?d \<Longrightarrow> ?Q *v b m = c *s b (Suc m)" for m using B(4) e by simp
  have per: "b (?d + m) = z *s b m" for m using cycle_period[of ?P "e i" z m] z(2) unfolding b_def by simp
  have "\<exists>p. cinner (e p) (b (?d - 1)) \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "b (?d - 1) = 0" using vector_expansion[OF e, of "b (?d - 1)"] by simp
    thus False using o[of "?d - 1" "?d - 1"] d by simp
  qed
  then obtain p where p: "cinner (e p) (b (?d - 1)) \<noteq> 0" by blast
  obtain l \<beta> where l: "l < ?d" "e p = \<beta> *s b l" using ex by blast
  have ld: "l = ?d - 1" using p o[of l "?d - 1"] l d by (auto simp: cinner_scale_left split: if_splits)
  have \<beta>: "\<beta> \<noteq> 0" using e[of p p] l(2) by auto
  have ep: "e p = \<beta> *s b (?d - 1)" using l(2) ld by simp
  have orp: "cinner (e p) (b m) = 0" if "m < ?d - 1" for m unfolding ep cinner_scale_left using o[of "?d - 1" m] that by simp
  have pi: "p \<noteq> i" using orp[of 0] d e[of i i] by (auto simp: b0)
  have "1 < ?d - 1" using d by linarith
  hence pq: "p \<noteq> q" using orp[of 1] e[of q q] b1 by auto
  obtain s where s: "agree_off (K p) (K i) y (e p) (e i) s" using T[OF pi] by blast
  obtain s' where s': "agree_off (K p) (K q) y (e p) (e q) s'" using T[OF pq] by blast
  let ?Z = "mover (K p) y (e p) (e i)" and ?X = "mover (K p) y (e p) (e q)"
  have c01: "c \<noteq> 0" "c \<noteq> 1" and s0: "s \<noteq> 0" "s' \<noteq> 0" using c s s' unfolding tied_def agree_off_def by blast+
  have bd: "b ?d = z *s b 0" using per[of 0] by simp
  have "?Q = mscale (\<beta> * c * z) (mover (K i) y (e p) (e i))"
  proof (rule mover_unique[OF K V mover_diagonal[OF K]])
    have "?Q *v e p = (\<beta> * c) *s b ?d" unfolding ep matrix_vector_scale using Qs[of "?d - 1"] d by (simp add: vec.scale_scale)
    thus "?Q *v e p = (\<beta> * c * z) *s e i" unfolding bd b0 by (simp add: vec.scale_scale)
  qed
  hence Z: "(\<beta> * c * z) *s (?Z *v b m) = s *s (?Q *v b m)" if "m < ?d - 1" for m
    using s orp[OF that] unfolding agree_off_def by (simp add: mscale_vector vec.scale_scale mult_ac)
  have "matrix_power ?P 2 = mscale (\<beta> * z) (mover (K q) y (e p) (e q))"
  proof (rule mover_unique[OF K V diagonal_power[OF mover_diagonal[OF K]]])
    have "matrix_power ?P 2 *v e p = \<beta> *s b (2 + (?d - 1))" unfolding ep matrix_vector_scale b_def power_add_vector ..
    also have "2 + (?d - 1) = ?d + 1" using d by simp
    finally show "matrix_power ?P 2 *v e p = (\<beta> * z) *s e q" unfolding per b1 by (simp add: vec.scale_scale)
  qed
  hence X: "(\<beta> * z) *s (?X *v b m) = s' *s b (2 + m)" if "m < ?d - 1" for m
  proof -
    assume P2: "matrix_power ?P 2 = mscale (\<beta> * z) (mover (K q) y (e p) (e q))"
    have "b (2 + m) = (\<beta> * z) *s (mover (K q) y (e p) (e q) *v b m)" unfolding b_def power_add_vector P2 mscale_vector ..
    thus ?thesis using s' orp[OF that] unfolding agree_off_def by (simp add: vec.scale_scale mult_ac)
  qed
  define k where "k = \<beta> * c * z"
  have k: "k \<noteq> 0" using \<beta> c01 z by (simp add: k_def)
  have inv: "v = (1 / a) *s w" if "a \<noteq> 0" "a *s v = w" for a :: complex and v w :: "complex ^ 'd" using that by (auto simp: vec.scale_scale)
  have Z0: "?Z *v b 0 = (s / k) *s b 1" using inv[OF k Z[of 0, folded k_def]] d by (simp add: Q0 vec.scale_scale)
  have Zs: "?Z *v b m = (s / k * c) *s b (Suc m)" if "0 < m" "m < ?d - 1" for m
    using inv[OF k Z[of m, folded k_def]] that by (simp add: Qs vec.scale_scale)
  have ZZ: "?Z *v (?Z *v b 0) = (s / k * (s / k * c)) *s b 2" "?Z *v (?Z *v b 1) = (s / k * c * (s / k * c)) *s b 3"
    unfolding Z0 using Zs[of 1] Zs[of 2] d by (simp_all add: matrix_vector_scale vec.scale_scale numeral_2_eq_2 numeral_3_eq_3)
  have \<beta>z: "\<beta> * z \<noteq> 0" using \<beta> z by simp
  have X0: "?X *v b 0 = (s' / (\<beta> * z)) *s b 2" using inv[OF \<beta>z X[of 0]] d by (simp add: vec.scale_scale numeral_2_eq_2)
  have X1: "?X *v b 1 = (s' / (\<beta> * z)) *s b 3" using inv[OF \<beta>z X[of 1]] d by (simp add: vec.scale_scale numeral_3_eq_3)
  define \<rho> where "\<rho> = s / k * (s / k * c) / (s' / (\<beta> * z))"
  have \<rho>: "\<rho> * (s' / (\<beta> * z)) = s / k * (s / k * c)" using s0 \<beta>z by (simp add: \<rho>_def)
  have "?Z ** ?Z = mscale \<rho> ?X"
  proof (rule diagonal_determined[OF K _ _ V[of p i]])
    show "diagonal_on (K p) y (?Z ** ?Z)" by (rule diagonal_mult[OF mover_diagonal[OF K] mover_diagonal[OF K]])
    show "diagonal_on (K p) y (mscale \<rho> ?X)" using mover_diagonal[OF K, of p "e p" "e q"] unfolding diagonal_on_def mscale_vector by (metis vec.scale_scale)
    show "(?Z ** ?Z) *v e i = mscale \<rho> ?X *v e i" using ZZ(1) X0 \<rho> unfolding b0 by (simp add: matrix_vector_mul_assoc[symmetric] mscale_vector vec.scale_scale)
  qed
  hence "?Z *v (?Z *v b 1) = \<rho> *s (?X *v b 1)" by (simp add: matrix_vector_mul_assoc mscale_vector)
  hence "(s / k * c * (s / k * c)) *s b 3 = (s / k * (s / k * c)) *s b 3" unfolding ZZ X1 vec.scale_scale \<rho> .
  moreover have "b 3 \<noteq> 0" using o[of 3 3] d by auto
  ultimately have "s / k * c * (s / k * c) = s / k * (s / k * c)" by (simp only: vec.scale_cancel_right) simp
  hence "(s / k * (s / k * c)) * c = (s / k * (s / k * c)) * 1" by (metis mult.assoc mult.commute mult_1_right)
  moreover have "s / k * (s / k * c) \<noteq> 0" using s0 k c01 by simp
  ultimately have "c = 1" using mult_left_cancel by blast
  thus False using c01 by simp
qed

theorem not_all_tied:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite" and e :: "'d \<Rightarrow> complex ^ 'd"
  assumes d: "4 \<le> CARD('d)" and K: "\<And>i. basis_on (K i) y" and V: "\<And>i p. unbiased_to (K i) y (e p)"
    and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)" and T: "\<And>i q. i \<noteq> q \<Longrightarrow> \<exists>c. tied (K i) (K q) y (e i) (e q) c"
  shows False
proof -
  have "2 \<le> CARD('d)" using d by simp
  then obtain i q :: 'd where iq: "i \<noteq> q" using two_elements by blast
  obtain c where c: "tied (K i) (K q) y (e i) (e q) c" using T[OF iq] by blast
  show False by (rule tied_pair_impossible[OF d K V e c]) (use T tied_iff_agree_off in blast)
qed

end
