theory Weighted_Cycles
  imports Product_Limits Entanglement_Breaking_Rank.Same_Operator_System Entanglement_Breaking_Rank.Finite_Test
begin

section \<open>Weighted cycles\<close>

text \<open>Let $P$ be unitary, let $e$ be a unit vector, and let $Q=P(cI+(1-c)ee^*)$ with $c\neq0,1$. If the forms of the powers
of $P$ and $Q$ take the value $\frac1d\operatorname{tr}$ at $e$ and at the vectors of a set $V$, then $e,Pe,\dots,P^{d-1}e$ is an
orthonormal basis that contains every vector of $V$ up to a factor.\<close>

lemma vector_expansion:
  fixes e :: "'d \<Rightarrow> complex ^ 'd::finite"
  assumes "\<And>p q. cinner (e p) (e q) = (if p = q then 1 else 0)"
  shows "(\<Sum>q\<in>UNIV. cinner (e q) v *s e q) = v"
proof -
  have "(\<Sum>q\<in>UNIV. cinner (e q) v * e q $ i) = v $ i" for i
  proof -
    have "cinner (axis i 1) u = u $ i" for u :: "complex ^ 'd" by (simp add: cinner_def axis_def if_distrib[of cnj] if_distrib[of "\<lambda>z. z * _"] cong: if_cong)
    thus ?thesis using parseval[OF assms, of "axis i 1" v] by (simp add: mult.commute)
  qed
  thus ?thesis by (simp add: vec_eq_iff)
qed

lemma power_add_vector: "matrix_power P (a + b) *v v = matrix_power P a *v (matrix_power P b *v v)"
  by (induction a) (simp_all add: matrix_vector_mul_assoc[symmetric])

lemma power_isometry: "adj P ** P = mat 1 \<Longrightarrow> cinner (matrix_power P k *v u) (matrix_power P k *v v) = cinner u v"
proof (induction k)
  case (Suc k)
  have "cinner (P *v u) (P *v v) = cinner u v" for u v
    using cinner_adj_left[of P "P *v u" v] unfolding cinner_adj_left[of P "P *v u" v, symmetric] matrix_vector_mul_assoc Suc.prems by simp
  thus ?case using Suc by (simp add: matrix_vector_mul_assoc[symmetric])
qed simp

lemma matrix_vector_sum: "M *v (\<Sum>i\<in>I. f i) = (\<Sum>i\<in>I. M *v f i)" for M :: "complex ^ 'd::finite ^ 'd"
  by (induction I rule: infinite_finite_induct) (simp_all add: matrix_vector_right_distrib)

lemma sum_matrix_vector: "(\<Sum>i\<in>I. F i) *v v = (\<Sum>i\<in>I. F i *v v)" for F :: "'i \<Rightarrow> complex ^ 'd::finite ^ 'd"
  by (induction I rule: infinite_finite_induct) (simp_all add: matrix_vector_mult_add_rdistrib)

lemma cinner_sum: "cinner u (\<Sum>i\<in>I. f i) = (\<Sum>i\<in>I. cinner u (f i))" for u :: "complex ^ 'd::finite"
  by (induction I rule: infinite_finite_induct) (simp_all add: cinner_plus)

lemma trace_sum: "trace (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. trace (F i))" for F :: "'i \<Rightarrow> complex ^ 'd::finite ^ 'd"
  by (induction I rule: infinite_finite_induct) (simp_all add: trace_add, simp_all add: trace_def)

lemma trace_mscale: "trace (mscale c A) = c * trace A" for A :: "complex ^ 'd::finite ^ 'd"
  by (simp add: trace_def sum_distrib_left)

lemma cut_shift_power:
  fixes P Q :: "complex ^ 'd::finite ^ 'd"
  defines "p \<equiv> \<lambda>m. (*v) (matrix_power P m)"
  assumes Q: "\<And>v. Q *v v = c *s (P *v v) + ((1 - c) * cinner e v) *s (P *v e)"
  shows "(\<And>j. 1 \<le> j \<Longrightarrow> j \<le> n \<Longrightarrow> cinner e (p j e) = 0) \<Longrightarrow>
    matrix_power Q (Suc n) *v v = c ^ Suc n *s p (Suc n) v + (c ^ n * (1 - c)) *s (\<Sum>s\<le>n. cinner e (p s v) *s p (Suc n - s) e)"
proof (induction n)
  case 0 show ?case by (simp add: p_def Q)
next
  case (Suc n)
  let ?S = "\<lambda>n. \<Sum>s\<le>n. cinner e (p s v) *s p (Suc n - s) e"
  have P: "P *v p m u = p (Suc m) u" for m u by (simp add: p_def matrix_vector_mul_assoc)
  have z: "cinner e (?S n) = 0" unfolding cinner_sum cinner_scale_right by (intro sum.neutral) (simp add: Suc.prems)
  have S: "P *v ?S n = (\<Sum>s\<le>n. cinner e (p s v) *s p (Suc (Suc n) - s) e)"
    unfolding matrix_vector_sum matrix_vector_scale P by (intro sum.cong) (simp_all add: Suc_diff_le)
  have IH: "matrix_power Q (Suc n) *v v = c ^ Suc n *s p (Suc n) v + (c ^ n * (1 - c)) *s ?S n" using Suc by simp
  have "matrix_power Q (Suc (Suc n)) *v v = Q *v (matrix_power Q (Suc n) *v v)" by (simp add: matrix_vector_mul_assoc)
  also have "\<dots> = c *s (P *v (c ^ Suc n *s p (Suc n) v + (c ^ n * (1 - c)) *s ?S n)) + ((1 - c) * (c ^ Suc n * cinner e (p (Suc n) v))) *s (P *v e)"
    unfolding IH Q cinner_plus cinner_scale_right z by simp
  also have "\<dots> = c ^ Suc (Suc n) *s p (Suc (Suc n)) v + (c ^ Suc n * (1 - c)) *s (P *v ?S n + cinner e (p (Suc n) v) *s (P *v e))"
    unfolding matrix_vector_right_distrib matrix_vector_scale P by (simp add: vec.scale_right_distrib vec.scale_scale mult_ac)
  also have "P *v ?S n + cinner e (p (Suc n) v) *s (P *v e) = ?S (Suc n)" unfolding S by (simp add: p_def)
  finally show ?case .
qed

text \<open>Let $D_m=\sum_{s<m}P^{m-s}e\,(P^{-s}e)^*$. If all $D_m$ have a constant diagonal at the vectors of $V$, then the vectors
$P^me$ are an orthonormal basis, and every vector of $V$ is a multiple of one of them.\<close>

theorem cycle_of_constant_diagonals:
  fixes P :: "complex ^ 'd::finite ^ 'd"
  defines "p \<equiv> \<lambda>m. (*v) (matrix_power P m)"
  assumes U: "adj P ** P = mat 1" and e: "cinner e e = 1" "e \<in> V"
    and diag: "\<And>n v. (\<And>j. 1 \<le> j \<Longrightarrow> j \<le> n \<Longrightarrow> cinner e (p j e) = 0) \<Longrightarrow> v \<in> V \<Longrightarrow>
      cinner v (\<Sum>s\<le>n. cinner e (p s v) *s p (Suc n - s) e) = of_nat (Suc n) * cinner e (p (Suc n) e) / CARD('d)"
    and scalar: "\<And>z v. p CARD('d) e = z *s e \<Longrightarrow> p CARD('d) v = z *s v"
  shows "j < CARD('d) \<Longrightarrow> k < CARD('d) \<Longrightarrow> cinner (p j e) (p k e) = (if j = k then 1 else 0)"
    and "\<exists>z. z \<noteq> 0 \<and> p CARD('d) e = z *s e"
    and "v \<in> V \<Longrightarrow> \<exists>l < CARD('d). \<exists>\<beta>. v = \<beta> *s p l e"
proof -
  let ?d = "CARD('d)"
  have add: "p (a + b) v = p a (p b v)" for a b v unfolding p_def by (rule power_add_vector)
  have iso: "cinner (p k u) (p k v) = cinner u v" for k u v unfolding p_def by (rule power_isometry[OF U])
  have p0: "p 0 v = v" for v by (simp add: p_def)
  have d0: "0 < ?d" by simp
  define D where "D n = (\<Sum>s\<le>n. outer (p (Suc n - s) e) (adj (matrix_power P s) *v e))" for n
  have Dv: "D n *v v = (\<Sum>s\<le>n. cinner e (p s v) *s p (Suc n - s) e)" for n v
    unfolding D_def sum_matrix_vector by (simp add: cinner_outer cinner_adj_left p_def)
  have trD: "trace (D n) = of_nat (Suc n) * cinner e (p (Suc n) e)" for n
  proof -
    have "trace (D n) = (\<Sum>s\<le>n. cinner e (p s (p (Suc n - s) e)))"
      unfolding D_def trace_sum by (simp add: Finite_Test.trace_outer cinner_adj_left p_def)
    also have "\<dots> = (\<Sum>s\<le>n. cinner e (p (Suc n) e))" by (intro sum.cong refl) (simp add: add[symmetric])
    finally show ?thesis by simp
  qed
  have VD: "cinner v (D n *v v) = trace (D n) / ?d" if z: "\<And>j. 1 \<le> j \<Longrightarrow> j \<le> n \<Longrightarrow> cinner e (p j e) = 0" and v: "v \<in> V" for n v
    unfolding Dv trD by (rule diag[OF z v])
  have z: "1 \<le> m \<Longrightarrow> m < ?d \<Longrightarrow> cinner e (p m e) = 0" for m
  proof (induction m rule: less_induct)
    case (less m)
    obtain n where m: "m = Suc n" using less.prems by (cases m) auto
    have zn: "cinner e (p j e) = 0" if "1 \<le> j" "j \<le> n" for j by (rule less.IH) (use that less.prems m in auto)
    have "cinner e (D n *v e) = (\<Sum>s\<le>n. if s = 0 then cinner e (p (Suc n) e) else 0)"
      unfolding Dv cinner_sum cinner_scale_right by (intro sum.cong refl) (use zn in \<open>auto simp: p0 e\<close>)
    hence "cinner e (D n *v e) = cinner e (p (Suc n) e)" by simp
    hence "cinner e (p m e) = of_nat m * cinner e (p m e) / ?d" using VD[OF zn e(2)] unfolding trD m by simp
    hence "of_nat ?d * cinner e (p m e) = of_nat m * cinner e (p m e)" using d0 by (simp add: field_simps)
    thus ?case using less.prems(2) by simp
  qed
  have lt: "cinner (p j e) (p k e) = 0" if "j < k" "k < j + ?d" for j k
  proof -
    have "cinner (p j e) (p k e) = cinner (p j e) (p j (p (k - j) e))" using that by (simp add: add[symmetric])
    also have "\<dots> = 0" unfolding iso by (rule z) (use that in auto)
    finally show ?thesis .
  qed
  have ne: "cinner (p j e) (p k e) = (if j = k then 1 else 0)" if "j < ?d" "k < ?d" for j k
  proof -
    consider "j = k" | "j < k" | "k < j" by linarith
    thus ?thesis
    proof cases
      case 1 thus ?thesis by (simp add: iso e)
    next
      case 2 thus ?thesis using lt[of j k] that by simp
    next
      case 3 thus ?thesis using cinner_zero_flip[OF lt[of k j]] that by simp
    qed
  qed
  show "j < ?d \<Longrightarrow> k < ?d \<Longrightarrow> cinner (p j e) (p k e) = (if j = k then 1 else 0)" by (rule ne)
  obtain h :: "'d \<Rightarrow> nat" where h: "bij_betw h UNIV {0..<?d}" using ex_bij_betw_finite_nat[of "UNIV :: 'd set"] by auto
  have hl: "h i < ?d" for i using bij_betwE[OF h] by auto
  have hi: "h i = h j \<longleftrightarrow> i = j" for i j using bij_betw_imp_inj_on[OF h] by (auto simp: inj_eq)
  have ho: "\<exists>i. h i = l" if "l < ?d" for l using bij_betw_imp_surj_on[OF h] that by (metis atLeastLessThan_iff image_iff zero_le)
  have ex: "(\<Sum>i\<in>UNIV. cinner (p (h i) e) v *s p (h i) e) = v" for v
    by (rule vector_expansion) (simp add: ne hl hi)
  have one: "v = cinner (p l e) v *s p l e" if "l < ?d" "\<And>j. j < ?d \<Longrightarrow> j \<noteq> l \<Longrightarrow> cinner (p j e) v = 0" for v l
  proof -
    have "\<exists>i. h i = l" by (rule ho[OF that(1)])
    then obtain i where i: "h i = l" ..
    have "cinner (p (h j) e) v *s p (h j) e = (if j = i then cinner (p l e) v *s p l e else 0)" for j
    proof (cases "j = i")
      case False
      hence "cinner (p (h j) e) v = 0" using hi[of j i] unfolding i by (intro that(2) hl) simp
      thus ?thesis using False by simp
    qed (simp add: i)
    hence "(\<Sum>j\<in>UNIV. cinner (p (h j) e) v *s p (h j) e) = cinner (p l e) v *s p l e" by simp
    thus ?thesis by (simp only: ex)
  qed
  define \<zeta> where "\<zeta> = cinner e (p ?d e)"
  have pd: "p ?d e = \<zeta> *s e"
    using one[OF d0, of "p ?d e"] lt[of _ ?d] unfolding p0 \<zeta>_def by auto
  have \<zeta>0: "\<zeta> \<noteq> 0"
  proof
    assume "\<zeta> = 0"
    hence "p ?d e = 0" using pd by simp
    thus False using iso[of ?d e e] e by simp
  qed
  show "\<exists>z. z \<noteq> 0 \<and> p ?d e = z *s e" using pd \<zeta>0 by blast
  have pdv: "p ?d v = \<zeta> *s v" for v by (rule scalar[OF pd])
  show "\<exists>l < ?d. \<exists>\<beta>. v = \<beta> *s p l e" if v: "v \<in> V"
  proof -
    define \<epsilon> where "\<epsilon> l = cinner (p l e) v" for l
    have tail: "cinner e (p s v) = \<zeta> * \<epsilon> (?d - s)" if "s \<le> ?d" for s
    proof -
      have "cinner e (p s v) = cinner (p (?d - s) e) (p (?d - s) (p s v))" unfolding iso ..
      also have "p (?d - s) (p s v) = \<zeta> *s v" using that by (simp add: add[symmetric] pdv)
      finally show ?thesis by (simp add: \<epsilon>_def cinner_scale_right)
    qed
    have sum0: "(\<Sum>s\<le>n. \<epsilon> (?d - s) * cnj (\<epsilon> (Suc n - s))) = 0" if n: "Suc n < ?d" for n
    proof -
      have "cinner v (D n *v v) = 0" using VD[of n, OF z v] z[of "Suc n"] n unfolding trD by simp
      hence "(\<Sum>s\<le>n. \<zeta> * (\<epsilon> (?d - s) * cnj (\<epsilon> (Suc n - s)))) = 0"
        unfolding Dv cinner_sum cinner_scale_right using n by (simp add: tail \<epsilon>_def cinner_commute[of v] mult.assoc)
      thus ?thesis unfolding sum_distrib_left[symmetric] using \<zeta>0 by simp
    qed
    define L where "L = {l \<in> {1..?d}. \<epsilon> l \<noteq> 0}"
    have \<epsilon>d: "\<epsilon> ?d = cnj \<zeta> * \<epsilon> 0" unfolding \<epsilon>_def pd p0 by (simp add: cinner_scale_left)
    have inL: "(if l = 0 then ?d else l) \<in> L" if "l < ?d" "\<epsilon> l \<noteq> 0" for l using that \<zeta>0 d0 by (auto simp: L_def \<epsilon>d)
    have fin: "finite L" by (simp add: L_def)
    have single: "a = b" if ab: "a \<in> L" "b \<in> L" for a b
    proof (rule ccontr)
      assume "a \<noteq> b"
      define x y where "x = Min L" and "y = Max L"
      have ne: "L \<noteq> {}" using ab by blast
      have x: "x \<in> L" "\<And>l. l \<in> L \<Longrightarrow> x \<le> l" and y: "y \<in> L" "\<And>l. l \<in> L \<Longrightarrow> l \<le> y"
        unfolding x_def y_def using fin ne by simp_all
      have xy: "x < y" using x(2)[OF ab(1)] x(2)[OF ab(2)] y(2)[OF ab(1)] y(2)[OF ab(2)] \<open>a \<noteq> b\<close> by linarith
      have b: "1 \<le> x" "y \<le> ?d" using x(1) y(1) by (auto simp: L_def)
      define n where "n = ?d - (y - x) - 1"
      have n: "Suc n = ?d - (y - x)" "Suc n < ?d" using xy b by (auto simp: n_def)
      have "\<epsilon> (?d - s) * cnj (\<epsilon> (Suc n - s)) = (if s = ?d - y then \<epsilon> y * cnj (\<epsilon> x) else 0)" if s: "s \<le> n" for s
      proof (cases "s = ?d - y")
        case True
        have "?d - s = y" "Suc n - s = x" using True n b xy by auto
        thus ?thesis using True by simp
      next
        case False
        have "?d - s \<notin> L \<or> Suc n - s \<notin> L"
        proof (rule ccontr)
          assume "\<not> ?thesis"
          hence "?d - s \<le> y" "x \<le> Suc n - s" using x(2) y(2) by auto
          thus False using False n b xy s by auto
        qed
        moreover have "1 \<le> ?d - s" "?d - s \<le> ?d" "1 \<le> Suc n - s" "Suc n - s \<le> ?d" using s n by auto
        ultimately have "\<epsilon> (?d - s) = 0 \<or> \<epsilon> (Suc n - s) = 0" by (auto simp: L_def)
        thus ?thesis using False by auto
      qed
      hence "(\<Sum>s\<le>n. \<epsilon> (?d - s) * cnj (\<epsilon> (Suc n - s))) = (\<Sum>s\<le>n. if s = ?d - y then \<epsilon> y * cnj (\<epsilon> x) else 0)" by (intro sum.cong) auto
      also have "\<dots> = \<epsilon> y * cnj (\<epsilon> x)" using n b xy by auto
      finally have "\<epsilon> y * cnj (\<epsilon> x) = 0" using sum0[OF n(2)] by simp
      thus False using x(1) y(1) by (simp add: L_def)
    qed
    show ?thesis
    proof (cases "\<exists>l < ?d. \<epsilon> l \<noteq> 0")
      case True
      then obtain l where l: "l < ?d" "\<epsilon> l \<noteq> 0" by blast
      have "cinner (p j e) v = 0" if "j < ?d" "j \<noteq> l" for j
      proof (rule ccontr)
        assume "cinner (p j e) v \<noteq> 0"
        hence "(if j = 0 then ?d else j) = (if l = 0 then ?d else l)" using single[OF inL inL] l that unfolding \<epsilon>_def by blast
        thus False using that l by (auto split: if_splits)
      qed
      from one[OF l(1) this] l(1) show ?thesis by blast
    next
      case False
      hence "v = 0 *s p 0 e" using one[OF d0, of v] d0 unfolding \<epsilon>_def by auto
      thus ?thesis using d0 by blast
    qed
  qed
qed


theorem weighted_cycle:
  fixes P Q :: "complex ^ 'd::finite ^ 'd"
  defines "p \<equiv> \<lambda>m. (*v) (matrix_power P m)"
  assumes U: "adj P ** P = mat 1" and e: "cinner e e = 1" "e \<in> V" and c: "c \<noteq> 0" "c \<noteq> 1"
    and Q: "\<And>v. Q *v v = c *s (P *v v) + ((1 - c) * cinner e v) *s (P *v e)"
    and VP: "\<And>v m. v \<in> V \<Longrightarrow> cinner v (matrix_power P m *v v) = trace (matrix_power P m) / CARD('d)"
    and VQ: "\<And>v m. v \<in> V \<Longrightarrow> cinner v (matrix_power Q m *v v) = trace (matrix_power Q m) / CARD('d)"
    and scalar: "\<And>z v. p CARD('d) e = z *s e \<Longrightarrow> p CARD('d) v = z *s v"
  shows "j < CARD('d) \<Longrightarrow> k < CARD('d) \<Longrightarrow> cinner (p j e) (p k e) = (if j = k then 1 else 0)"
    and "\<exists>z. z \<noteq> 0 \<and> p CARD('d) e = z *s e"
    and "v \<in> V \<Longrightarrow> \<exists>l < CARD('d). \<exists>\<beta>. v = \<beta> *s p l e"
proof -
  let ?d = "CARD('d)"
  have add: "p (a + b) v = p a (p b v)" for a b v unfolding p_def by (rule power_add_vector)
  define D where "D n = (\<Sum>s\<le>n. outer (p (Suc n - s) e) (adj (matrix_power P s) *v e))" for n
  have Dv: "D n *v v = (\<Sum>s\<le>n. cinner e (p s v) *s p (Suc n - s) e)" for n v
    unfolding D_def sum_matrix_vector by (simp add: cinner_outer cinner_adj_left p_def)
  have trD: "trace (D n) = of_nat (Suc n) * cinner e (p (Suc n) e)" for n
  proof -
    have "trace (D n) = (\<Sum>s\<le>n. cinner e (p s (p (Suc n - s) e)))"
      unfolding D_def trace_sum by (simp add: Finite_Test.trace_outer cinner_adj_left p_def)
    also have "\<dots> = (\<Sum>s\<le>n. cinner e (p (Suc n) e))" by (intro sum.cong refl) (simp add: add[symmetric])
    finally show ?thesis by simp
  qed
  have VD: "cinner v (D n *v v) = trace (D n) / ?d" if z: "\<And>j. 1 \<le> j \<Longrightarrow> j \<le> n \<Longrightarrow> cinner e (p j e) = 0" and v: "v \<in> V" for n v
  proof -
    let ?k = "c ^ n * (1 - c)"
    have k: "?k \<noteq> 0" using c by simp
    have Qv: "matrix_power Q (Suc n) *v v = c ^ Suc n *s p (Suc n) v + ?k *s (D n *v v)" for v
      unfolding Dv p_def by (rule cut_shift_power[OF Q]) (use z in \<open>simp add: p_def\<close>)
    have "matrix_power Q (Suc n) = mscale (c ^ Suc n) (matrix_power P (Suc n)) + mscale ?k (D n)"
      unfolding matrix_eq matrix_vector_mult_add_rdistrib mscale_vector Qv p_def by simp
    hence "trace (matrix_power Q (Suc n)) = c ^ Suc n * trace (matrix_power P (Suc n)) + ?k * trace (D n)" by (simp only: trace_add trace_mscale)
    moreover have "cinner v (matrix_power Q (Suc n) *v v) = c ^ Suc n * cinner v (matrix_power P (Suc n) *v v) + ?k * cinner v (D n *v v)"
      unfolding Qv cinner_plus cinner_scale_right p_def ..
    ultimately have "?k * cinner v (D n *v v) = ?k * (trace (D n) / ?d)" unfolding VP[OF v] VQ[OF v] by (simp add: add_divide_distrib)
    thus ?thesis using k mult_left_cancel by blast
  qed
  have diag: "cinner v (\<Sum>s\<le>n. cinner e (p s v) *s p (Suc n - s) e) = of_nat (Suc n) * cinner e (p (Suc n) e) / CARD('d)"
    if "\<And>j. 1 \<le> j \<Longrightarrow> j \<le> n \<Longrightarrow> cinner e (p j e) = 0" "v \<in> V" for n v
    using VD[OF that] unfolding Dv trD .
  note C = cycle_of_constant_diagonals[OF U e diag[unfolded p_def] scalar[unfolded p_def]]
  show "j < ?d \<Longrightarrow> k < ?d \<Longrightarrow> cinner (p j e) (p k e) = (if j = k then 1 else 0)" unfolding p_def by (rule C(1))
  show "\<exists>z. z \<noteq> 0 \<and> p ?d e = z *s e" unfolding p_def by (rule C(2))
  show "v \<in> V \<Longrightarrow> \<exists>l < ?d. \<exists>\<beta>. v = \<beta> *s p l e" unfolding p_def by (rule C(3))
qed

end
