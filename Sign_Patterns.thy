theory Sign_Patterns
  imports "HOL-Analysis.Analysis" "HOL-Computational_Algebra.Fundamental_Theorem_Algebra" "HOL-Library.Multiset_Order"
begin

section \<open>Sign patterns of real polynomials\<close>

text \<open>Two families $q_i$ and $\tilde q_i$ of real polynomials have the same sign pattern if an increasing bijection $h$ of the real line
satisfies $\mathrm{sgn}\,q_i(t)=\mathrm{sgn}\,\tilde q_i(h(t))$.  We prove that the signs of finitely many polynomials in the coefficients
determine the sign pattern.  This is the elimination step of Tarski and Seidenberg, in the form of Cohen and H\"ormander.\<close>

definition increasing_bijection :: "(real \<Rightarrow> real) \<Rightarrow> bool" where
  "increasing_bijection h \<longleftrightarrow> strict_mono h \<and> surj h"

lemma increasing_bijectionD:
  assumes "increasing_bijection h"
  shows "h a < h b \<longleftrightarrow> a < b" "h a = h b \<longleftrightarrow> a = b" "\<exists>a. h a = c"
  using assms unfolding increasing_bijection_def by (auto simp: strict_mono_less strict_mono_eq surj_def) metis

lemma increasing_bijection_inverse:
  assumes h: "increasing_bijection h"
  shows "increasing_bijection (inv h)" "h (inv h t) = t" "inv h (h t) = t"
proof -
  have s: "surj h" and i: "inj h" using h unfolding increasing_bijection_def by (auto intro: strict_mono_imp_inj_on)
  show e: "h (inv h t) = t" "inv h (h t) = t" for t by (rule surj_f_inv_f[OF s], rule inv_f_f[OF i])
  have "strict_mono (inv h)" by (rule strict_monoI) (metis e(1) increasing_bijectionD(1)[OF h])
  thus "increasing_bijection (inv h)" unfolding increasing_bijection_def using e(2) by (auto simp: surj_def) metis
qed

lemma extend_increasing:
  fixes g :: "real \<Rightarrow> real"
  assumes "finite F" and "\<And>a b. a \<in> F \<Longrightarrow> b \<in> F \<Longrightarrow> a < b \<Longrightarrow> g a < g b"
  shows "\<exists>k. increasing_bijection k \<and> (\<forall>a\<in>F. k a = g a)"
  using assms
proof (induction F rule: finite_linorder_max_induct)
  case empty show ?case by (rule exI[of _ id]) (simp add: increasing_bijection_def strict_mono_def)
next
  case (insert m F)
  then obtain k where k: "increasing_bijection k" "\<And>a. a \<in> F \<Longrightarrow> k a = g a" by auto
  note kd = increasing_bijectionD[OF k(1)]
  show ?case
  proof (cases "F = {}")
    case True
    have "increasing_bijection (\<lambda>t. t + (g m - m))" unfolding increasing_bijection_def strict_mono_def surj_def
      by (auto intro: exI[of _ "_ - (g m - m)"])
    thus ?thesis using True by (intro exI[of _ "\<lambda>t. t + (g m - m)"]) simp
  next
    case False
    define a where "a = Max F"
    have a: "a \<in> F" "\<And>b. b \<in> F \<Longrightarrow> b \<le> a" using False insert(1) by (simp_all add: a_def)
    have am: "a < m" using a(1) insert(2) by blast
    have gam: "g a < g m" using insert.prems a(1) am by simp
    define s where "s = (g m - g a) / (m - a)"
    have s: "0 < s" using am gam by (simp add: s_def)
    define k' where "k' t = (if t \<le> a then k t else g a + s * (t - a))" for t
    have ka: "k a = g a" by (rule k(2)[OF a(1)])
    have "strict_mono k'"
    proof (rule strict_monoI)
      fix x y :: real assume xy: "x < y"
      consider "y \<le> a" | "x \<le> a" "a < y" | "a < x" by linarith
      thus "k' x < k' y"
      proof cases
        case 1 thus ?thesis using xy kd(1) by (simp add: k'_def)
      next
        case 2
        have "k x \<le> g a" using 2(1) kd(1)[of x a] ka by (cases "x = a") auto
        moreover have "0 < s * (y - a)" using s 2(2) by simp
        ultimately show ?thesis using 2 by (simp add: k'_def)
      next
        case 3 thus ?thesis using xy s by (simp add: k'_def)
      qed
    qed
    moreover have "\<exists>t. k' t = c" for c
    proof (cases "c \<le> g a")
      case True
      obtain t where t: "k t = c" using kd(3) by blast
      hence "t \<le> a" using True kd(1)[of a t] ka by force
      thus ?thesis using t by (intro exI[of _ t]) (simp add: k'_def)
    next
      case False
      hence "0 < (c - g a) / s" using s by simp
      thus ?thesis using s by (intro exI[of _ "a + (c - g a) / s"]) (simp add: k'_def)
    qed
    ultimately have "increasing_bijection k'" unfolding increasing_bijection_def surj_def by metis
    moreover have "k' m = g m" using am by (simp add: k'_def s_def)
    moreover have "k' b = g b" if "b \<in> F" for b using a(2)[OF that] k(2)[OF that] by (simp add: k'_def)
    ultimately show ?thesis by (intro exI[of _ k']) simp
  qed
qed

subsection \<open>Gaps between finitely many points\<close>

definition same_side :: "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "same_side Z h t s \<longleftrightarrow> (\<forall>z\<in>Z. (z < t \<longleftrightarrow> h z < s) \<and> (t < z \<longleftrightarrow> s < h z))"

lemma same_side_between:
  assumes "same_side Z id t a" "same_side Z id t b" "t \<notin> Z" "a \<le> c" "c \<le> b"
  shows "same_side Z id t c" "c \<notin> Z"
  using assms unfolding same_side_def id_def by (metis less_le_trans le_less_trans linorder_neqE_linordered_idom order_less_irrefl)+

lemma same_sign_without_root:
  fixes q :: "real poly"
  assumes "\<And>c. min a b \<le> c \<Longrightarrow> c \<le> max a b \<Longrightarrow> poly q c \<noteq> 0"
  shows "sgn (poly q a) = sgn (poly q b)"
proof (rule ccontr)
  assume n: "sgn (poly q a) \<noteq> sgn (poly q b)"
  have ab: "poly q a \<noteq> 0" "poly q b \<noteq> 0" using assms[of a] assms[of b] by auto
  hence m: "poly q a * poly q b < 0" using n by (auto simp: sgn_real_def mult_less_0_iff split: if_splits)
  have "a \<noteq> b" using n by auto
  thus False
  proof (cases "a < b")
    case True
    from poly_IVT[OF True m] obtain c where "a < c" "c < b" "poly q c = 0" by blast
    thus False using assms[of c] by simp
  next
    case False
    hence "b < a" using \<open>a \<noteq> b\<close> by simp
    from poly_IVT[OF this] m obtain c where "b < c" "c < a" "poly q c = 0" by (auto simp: mult.commute)
    thus False using assms[of c] by simp
  qed
qed

lemma sign_in_gap:
  fixes q :: "real poly"
  assumes "\<And>t. poly q t = 0 \<Longrightarrow> t \<in> Z" "same_side Z id t a" "same_side Z id t b" "t \<notin> Z"
  shows "sgn (poly q a) = sgn (poly q b)"
proof (rule same_sign_without_root)
  fix c assume c: "min a b \<le> c" "c \<le> max a b"
  have "c \<notin> Z"
    using same_side_between(2)[OF assms(2,3,4), of c] same_side_between(2)[OF assms(3,2,4), of c] c by (cases "a \<le> b") auto
  thus "poly q c \<noteq> 0" using assms(1) by blast
qed

text \<open>The sign of $p$ near the lower end of a gap follows from the signs of $p$ at the end point and of $p'$ in the gap.\<close>

definition lower_sign :: "real poly \<Rightarrow> real set \<Rightarrow> real \<Rightarrow> real" where
  "lower_sign p Z t = (if \<exists>z\<in>Z. z < t then (if poly p (Max {z\<in>Z. z < t}) = 0 then sgn (poly (pderiv p) t) else sgn (poly p (Max {z\<in>Z. z < t})))
     else - sgn (poly (pderiv p) t))"

lemma increment_sign:
  fixes p :: "real poly"
  assumes Z: "\<And>t. poly (pderiv p) t = 0 \<Longrightarrow> t \<in> Z" and t: "t \<notin> Z" and ab: "a < b" and g: "\<And>c. a < c \<Longrightarrow> c < b \<Longrightarrow> same_side Z id t c"
  shows "sgn (poly p b - poly p a) = sgn (poly (pderiv p) t)"
proof -
  obtain c where c: "a < c" "c < b" "poly p b - poly p a = (b - a) * poly (pderiv p) c" using poly_MVT[OF ab, of p] by blast
  have "sgn (poly (pderiv p) c) = sgn (poly (pderiv p) t)" by (rule sign_in_gap[OF Z g[OF c(1,2)] _ t]) (simp_all add: same_side_def)
  thus ?thesis unfolding c(3) using ab by (simp add: sgn_mult)
qed

lemma nonconstant_unbounded:
  fixes p :: "real poly"
  assumes "pderiv p \<noteq> 0"
  shows "\<exists>r. \<forall>z. r \<le> \<bar>z\<bar> \<longrightarrow> B \<le> \<bar>poly p z\<bar>"
proof (cases p)
  case (pCons a q)
  hence "q \<noteq> 0" using assms by auto
  from poly_infinity[OF this, of B a] show ?thesis unfolding pCons by simp
qed

lemma lower_sign_attained:
  fixes p :: "real poly"
  assumes Z: "\<And>t. poly (pderiv p) t = 0 \<Longrightarrow> t \<in> Z" and fin: "finite Z" and p: "pderiv p \<noteq> 0" and t: "t \<notin> Z"
  shows "\<exists>l<t. same_side Z id t l \<and> sgn (poly p l) = lower_sign p Z t"
proof (cases "\<exists>z\<in>Z. z < t")
  case True
  define a where "a = Max {z\<in>Z. z < t}"
  have "a \<in> {z\<in>Z. z < t}" unfolding a_def by (rule Max_in) (use True fin in auto)
  hence a: "a \<in> Z" "a < t" by auto
  have am: "z \<le> a" if "z \<in> Z" "z < t" for z unfolding a_def by (rule Max_ge) (use that fin in auto)
  have gap: "same_side Z id t c" if "a < c" "c \<le> t" for c
    unfolding same_side_def id_def
  proof
    fix z assume z: "z \<in> Z"
    hence "z \<noteq> t" using t by blast
    thus "(z < t \<longleftrightarrow> z < c) \<and> (t < z \<longleftrightarrow> c < z)" using am[OF z] that by (cases "z < t") auto
  qed
  show ?thesis
  proof (cases "poly p a = 0")
    case z: True
    define l where "l = (a + t) / 2"
    have l: "a < l" "l < t" using a(2) by (simp_all add: l_def)
    have "sgn (poly p l - poly p a) = sgn (poly (pderiv p) t)" by (rule increment_sign[OF Z t l(1) gap]) (use l in auto)
    thus ?thesis using l gap[of l] z True unfolding lower_sign_def a_def[symmetric] by auto
  next
    case False
    have "isCont (poly p) a" by simp
    hence "\<exists>e>0. \<forall>x. \<bar>x - a\<bar> < e \<longrightarrow> \<bar>poly p x - poly p a\<bar> < \<bar>poly p a\<bar>"
      using False unfolding continuous_at_eps_delta by (auto simp: dist_real_def)
    then obtain e where e: "0 < e" "\<And>x. \<bar>x - a\<bar> < e \<Longrightarrow> \<bar>poly p x - poly p a\<bar> < \<bar>poly p a\<bar>" by blast
    obtain s where s: "0 < s" "s < e" "s < t - a" using dense[of 0 "min e (t - a)"] a(2) e(1) by auto
    define l where "l = a + s"
    have l: "a < l" "l < t" "\<bar>l - a\<bar> < e" using s by (simp_all add: l_def)
    have "sgn (poly p l) = sgn (poly p a)" using e(2)[OF l(3)] by (auto simp: sgn_real_def abs_real_def split: if_splits)
    thus ?thesis using l gap[of l] False True unfolding lower_sign_def a_def[symmetric] by auto
  qed
next
  case False
  have gap: "same_side Z id t c" if "c \<le> t" for c
    unfolding same_side_def id_def
  proof
    fix z assume z: "z \<in> Z"
    hence "z \<noteq> t" "\<not> z < t" using t False by blast+
    thus "(z < t \<longleftrightarrow> z < c) \<and> (t < z \<longleftrightarrow> c < z)" using that by auto
  qed
  let ?s = "sgn (poly (pderiv p) t)"
  have s: "?s \<noteq> 0" using Z t by (auto simp: sgn_zero_iff)
  obtain r where r: "\<And>z. r \<le> \<bar>z\<bar> \<Longrightarrow> \<bar>poly p t\<bar> + 1 \<le> \<bar>poly p z\<bar>" using nonconstant_unbounded[OF p] by blast
  define l where "l = min (t - 1) (- \<bar>r\<bar>)"
  have l: "l < t" "r \<le> \<bar>l\<bar>" by (auto simp: l_def)
  have "sgn (poly p t - poly p l) = ?s" by (rule increment_sign[OF Z t l(1) gap]) simp_all
  moreover have "\<bar>poly p t\<bar> + 1 \<le> \<bar>poly p l\<bar>" by (rule r[OF l(2)])
  ultimately have "sgn (poly p l) = - ?s" using s by (auto simp: sgn_real_def split: if_splits)
  thus ?thesis using l(1) gap[of l] False unfolding lower_sign_def by auto
qed

definition reflected :: "real poly \<Rightarrow> real poly" where "reflected p = pcompose p [:0, - 1:]"

lemma reflected: "poly (reflected p) t = poly p (- t)" "poly (pderiv (reflected p)) t = - poly (pderiv p) (- t)"
  by (simp_all add: reflected_def poly_pcompose pderiv_pcompose pderiv_pCons)

definition upper_sign :: "real poly \<Rightarrow> real set \<Rightarrow> real \<Rightarrow> real" where
  "upper_sign p Z t = lower_sign (reflected p) (uminus ` Z) (- t)"

lemma upper_sign_attained:
  fixes p :: "real poly"
  assumes Z: "\<And>t. poly (pderiv p) t = 0 \<Longrightarrow> t \<in> Z" and fin: "finite Z" and p: "pderiv p \<noteq> 0" and t: "t \<notin> Z"
  shows "\<exists>u>t. same_side Z id t u \<and> sgn (poly p u) = upper_sign p Z t"
proof -
  have "pderiv (reflected p) \<noteq> 0"
  proof
    assume "pderiv (reflected p) = 0"
    hence "poly (pderiv p) t = 0" for t using reflected(2)[of p "- t"] by simp
    thus False using p poly_all_0_iff_0 by blast
  qed
  moreover have "x \<in> uminus ` Z" if "poly (pderiv (reflected p)) x = 0" for x using that Z[of "- x"] unfolding reflected by (auto intro: image_eqI[of _ _ "- x"])
  ultimately have "\<exists>l. l < - t \<and> same_side (uminus ` Z) id (- t) l \<and> sgn (poly (reflected p) l) = lower_sign (reflected p) (uminus ` Z) (- t)"
    by (intro lower_sign_attained) (use fin t in auto)
  then obtain l where l: "l < - t" "same_side (uminus ` Z) id (- t) l" "sgn (poly (reflected p) l) = upper_sign p Z t"
    unfolding upper_sign_def by blast
  have "same_side Z id t (- l)" using l(2) unfolding same_side_def id_def by (auto simp: minus_less_iff less_minus_iff)
  thus ?thesis using l(1,3) unfolding reflected by (intro exI[of _ "- l"]) simp
qed

lemma root_in_gap_iff:
  fixes p :: "real poly"
  assumes Z: "\<And>t. poly (pderiv p) t = 0 \<Longrightarrow> t \<in> Z" and fin: "finite Z" and p: "pderiv p \<noteq> 0" and t: "t \<notin> Z"
  shows "(\<exists>c. same_side Z id t c \<and> poly p c = 0) \<longleftrightarrow> lower_sign p Z t \<noteq> upper_sign p Z t"
    and "(\<nexists>c. same_side Z id t c \<and> poly p c = 0) \<Longrightarrow> sgn (poly p t) = lower_sign p Z t"
proof -
  have between: "same_side Z id t c" if "same_side Z id t a" "same_side Z id t b" "a \<le> c" "c \<le> b" for a b c
    by (rule same_side_between(1)[OF that(1,2) t that(3,4)])
  have tt: "same_side Z id t t" by (simp add: same_side_def)
  obtain l where l: "l < t" "same_side Z id t l" "sgn (poly p l) = lower_sign p Z t" using lower_sign_attained[OF Z fin p t] by blast
  obtain u where u: "t < u" "same_side Z id t u" "sgn (poly p u) = upper_sign p Z t" using upper_sign_attained[OF Z fin p t] by blast
  have no: "sgn (poly p l) = sgn (poly p t) \<and> sgn (poly p t) = sgn (poly p u)" if n: "\<nexists>c. same_side Z id t c \<and> poly p c = 0"
  proof
    show "sgn (poly p l) = sgn (poly p t)" by (rule same_sign_without_root) (use n between[OF l(2) tt] l(1) in auto)
    show "sgn (poly p t) = sgn (poly p u)" by (rule same_sign_without_root) (use n between[OF tt u(2)] u(1) in auto)
  qed
  show "sgn (poly p t) = lower_sign p Z t" if "\<nexists>c. same_side Z id t c \<and> poly p c = 0" using no[OF that] l(3) by simp
  show "(\<exists>c. same_side Z id t c \<and> poly p c = 0) \<longleftrightarrow> lower_sign p Z t \<noteq> upper_sign p Z t"
  proof
    assume "\<exists>c. same_side Z id t c \<and> poly p c = 0"
    then obtain c where c: "same_side Z id t c" "poly p c = 0" by blast
    have cZ: "c \<notin> Z" using same_side_between(2)[OF c(1) c(1) t order_refl order_refl] .
    have sc: "same_side Z id c x" if "same_side Z id t x" for x using that c(1) unfolding same_side_def id_def by simp
    have "\<exists>l<c. same_side Z id c l \<and> sgn (poly p l) = lower_sign p Z c" by (rule lower_sign_attained[OF Z fin p cZ])
    then obtain l' where l': "l' < c" "same_side Z id c l'" "sgn (poly p l') = lower_sign p Z c" by blast
    have "\<exists>u>c. same_side Z id c u \<and> sgn (poly p u) = upper_sign p Z c" by (rule upper_sign_attained[OF Z fin p cZ])
    then obtain u' where u': "c < u'" "same_side Z id c u'" "sgn (poly p u') = upper_sign p Z c" by blast
    have cc: "same_side Z id c c" by (simp add: same_side_def)
    have "sgn (poly p c - poly p l') = sgn (poly (pderiv p) c)" by (rule increment_sign[OF Z cZ l'(1)]) (use same_side_between(1)[OF l'(2) cc cZ] in auto)
    moreover have "sgn (poly p u' - poly p c) = sgn (poly (pderiv p) c)" by (rule increment_sign[OF Z cZ u'(1)]) (use same_side_between(1)[OF cc u'(2) cZ] in auto)
    moreover have "sgn (poly (pderiv p) c) \<noteq> 0" using Z cZ by (auto simp: sgn_zero_iff)
    ultimately have ne: "lower_sign p Z c \<noteq> upper_sign p Z c" using l'(3) u'(3) c(2) by (auto simp: sgn_minus)
    have ct: "sgn (poly (pderiv p) c) = sgn (poly (pderiv p) t)" by (rule sign_in_gap[OF Z c(1) tt t])
    have s: "{z\<in>Z. z < c} = {z\<in>Z. z < t}" "(\<exists>z\<in>Z. z < c) \<longleftrightarrow> (\<exists>z\<in>Z. z < t)" using c(1) unfolding same_side_def id_def by auto
    have s': "{z\<in>uminus ` Z. z < - c} = {z\<in>uminus ` Z. z < - t}" "(\<exists>z\<in>uminus ` Z. z < - c) \<longleftrightarrow> (\<exists>z\<in>uminus ` Z. z < - t)" using c(1) unfolding same_side_def id_def by auto
    have "lower_sign p Z c = lower_sign p Z t" unfolding lower_sign_def s ct ..
    moreover have "upper_sign p Z c = upper_sign p Z t" unfolding upper_sign_def lower_sign_def s' reflected by (simp add: sgn_minus ct)
    ultimately show "lower_sign p Z t \<noteq> upper_sign p Z t" using ne by simp
  next
    assume "lower_sign p Z t \<noteq> upper_sign p Z t"
    thus "\<exists>c. same_side Z id t c \<and> poly p c = 0" using no l(3) u(3) by metis
  qed
qed

subsection \<open>The signs at the end points determine the pattern\<close>

lemma lower_sign_transfer:
  assumes h: "increasing_bijection h" and side: "same_side Z h t s" and fin: "finite Z"
    and d: "sgn (poly (pderiv p) t) = sgn (poly (pderiv p') s)" and e: "\<And>z. z \<in> Z \<Longrightarrow> sgn (poly p z) = sgn (poly p' (h z))"
  shows "lower_sign p Z t = lower_sign p' (h ` Z) s"
proof -
  have ex: "(\<exists>z\<in>Z. z < t) \<longleftrightarrow> (\<exists>z\<in>h ` Z. z < s)" using side unfolding same_side_def by auto
  show ?thesis
  proof (cases "\<exists>z\<in>Z. z < t")
    case True
    let ?a = "Max {z\<in>Z. z < t}"
    have a: "?a \<in> {z\<in>Z. z < t}" by (rule Max_in) (use True fin in auto)
    have "{z\<in>h ` Z. z < s} = h ` {z\<in>Z. z < t}" using side unfolding same_side_def by auto
    moreover have "mono h" using h unfolding increasing_bijection_def by (simp add: strict_mono_mono)
    moreover have "{z\<in>Z. z < t} \<noteq> {}" "finite {z\<in>Z. z < t}" using True fin by auto
    ultimately have m: "Max {z\<in>h ` Z. z < s} = h ?a" using mono_Max_commute[of h "{z\<in>Z. z < t}"] by simp
    have "sgn (poly p ?a) = sgn (poly p' (h ?a))" using e a by blast
    moreover from this have "poly p ?a = 0 \<longleftrightarrow> poly p' (h ?a) = 0" by (metis sgn_zero_iff)
    ultimately show ?thesis unfolding lower_sign_def ex[symmetric] m using True d by simp
  next
    case False thus ?thesis unfolding lower_sign_def ex[symmetric] using d by simp
  qed
qed

lemma upper_sign_transfer:
  assumes h: "increasing_bijection h" and side: "same_side Z h t s" and fin: "finite Z"
    and d: "sgn (poly (pderiv p) t) = sgn (poly (pderiv p') s)" and e: "\<And>z. z \<in> Z \<Longrightarrow> sgn (poly p z) = sgn (poly p' (h z))"
  shows "upper_sign p Z t = upper_sign p' (h ` Z) s"
proof -
  define h' where "h' x = - h (- x)" for x
  have "increasing_bijection h'"
    unfolding increasing_bijection_def
  proof
    show "strict_mono h'" by (rule strict_monoI) (simp add: h'_def increasing_bijectionD(1)[OF h])
    have "\<exists>x. y = h' x" for y
    proof -
      obtain a where "h a = - y" using increasing_bijectionD(3)[OF h] by blast
      thus ?thesis by (intro exI[of _ "- a"]) (simp add: h'_def)
    qed
    thus "surj h'" unfolding surj_def by blast
  qed
  moreover have "same_side (uminus ` Z) h' (- t) (- s)" using side unfolding same_side_def h'_def by auto
  ultimately have "lower_sign (reflected p) (uminus ` Z) (- t) = lower_sign (reflected p') (h' ` uminus ` Z) (- s)"
    by (rule lower_sign_transfer) (use fin d e in \<open>auto simp: reflected sgn_minus h'_def\<close>)
  moreover have "h' ` uminus ` Z = uminus ` h ` Z" by (auto simp: h'_def image_iff)
  ultimately show ?thesis unfolding upper_sign_def by simp
qed

lemma root_transfer:
  fixes p p' :: "real poly"
  assumes h: "increasing_bijection h" and fin: "finite Z" and p: "pderiv p \<noteq> 0" "pderiv p' \<noteq> 0"
    and Z: "\<And>t. poly (pderiv p) t = 0 \<Longrightarrow> t \<in> Z" and d: "\<And>t. sgn (poly (pderiv p) t) = sgn (poly (pderiv p') (h t))"
    and e: "\<And>z. z \<in> Z \<Longrightarrow> sgn (poly p z) = sgn (poly p' (h z))" and t: "t \<notin> Z"
  shows "(\<exists>c. same_side Z id t c \<and> poly p c = 0) \<longleftrightarrow> (\<exists>c. same_side (h ` Z) id (h t) c \<and> poly p' c = 0)"
    and "lower_sign p Z t = lower_sign p' (h ` Z) (h t)"
proof -
  have Z': "s \<in> h ` Z" if "poly (pderiv p') s = 0" for s
  proof -
    obtain a where a: "h a = s" using increasing_bijectionD(3)[OF h] by blast
    hence "sgn (poly (pderiv p) a) = 0" using d[of a] that by simp
    thus ?thesis using Z[of a] a by (auto simp: sgn_zero_iff)
  qed
  have t': "h t \<notin> h ` Z" using t increasing_bijectionD(2)[OF h] by auto
  have side: "same_side Z h t (h t)" unfolding same_side_def using increasing_bijectionD(1)[OF h] by simp
  show l: "lower_sign p Z t = lower_sign p' (h ` Z) (h t)" by (rule lower_sign_transfer[OF h side fin d e])
  have u: "upper_sign p Z t = upper_sign p' (h ` Z) (h t)" by (rule upper_sign_transfer[OF h side fin d e])
  have "(\<exists>c. same_side Z id t c \<and> poly p c = 0) \<longleftrightarrow> lower_sign p Z t \<noteq> upper_sign p Z t" by (rule root_in_gap_iff(1)[OF Z fin p(1) t])
  moreover have "(\<exists>c. same_side (h ` Z) id (h t) c \<and> poly p' c = 0) \<longleftrightarrow> lower_sign p' (h ` Z) (h t) \<noteq> upper_sign p' (h ` Z) (h t)"
    by (rule root_in_gap_iff(1)[OF Z' finite_imageI[OF fin] p(2) t'])
  ultimately show "(\<exists>c. same_side Z id t c \<and> poly p c = 0) \<longleftrightarrow> (\<exists>c. same_side (h ` Z) id (h t) c \<and> poly p' c = 0)" unfolding l u by blast
qed

theorem pattern_step:
  fixes p p' :: "real poly" and q q' :: "'i \<Rightarrow> real poly"
  assumes h: "increasing_bijection h" and I: "finite I" and p: "pderiv p \<noteq> 0" "pderiv p' \<noteq> 0"
    and d: "\<And>t. sgn (poly (pderiv p) t) = sgn (poly (pderiv p') (h t))" and q: "\<And>i t. i \<in> I \<Longrightarrow> sgn (poly (q i) t) = sgn (poly (q' i) (h t))"
    and r: "\<And>t. poly (pderiv p) t = 0 \<or> (\<exists>i\<in>I. q i \<noteq> 0 \<and> poly (q i) t = 0) \<Longrightarrow> sgn (poly p t) = sgn (poly p' (h t))"
  shows "\<exists>k. increasing_bijection k \<and> (\<forall>t. sgn (poly p t) = sgn (poly p' (k t))) \<and> (\<forall>i\<in>I. \<forall>t. sgn (poly (q i) t) = sgn (poly (q' i) (k t)))"
proof -
  note hd = increasing_bijectionD[OF h]
  define Z where "Z = {t. poly (pderiv p) t = 0} \<union> (\<Union>i\<in>{i\<in>I. q i \<noteq> 0}. {t. poly (q i) t = 0})"
  have fin: "finite Z" unfolding Z_def using I p(1) by (auto intro: poly_roots_finite)
  have Zp: "t \<in> Z" if "poly (pderiv p) t = 0" for t using that by (simp add: Z_def)
  have Zq: "t \<in> Z" if "i \<in> I" "q i \<noteq> 0" "poly (q i) t = 0" for i t using that by (auto simp: Z_def)
  have e: "sgn (poly p z) = sgn (poly p' (h z))" if "z \<in> Z" for z using that r unfolding Z_def by blast
  have Zp': "s \<in> h ` Z" if "poly (pderiv p') s = 0" for s
  proof -
    obtain a where a: "h a = s" using hd(3) by blast
    thus ?thesis using d[of a] that Zp[of a] by (auto simp: sgn_zero_iff)
  qed
  have Zq': "s \<in> h ` Z" if "i \<in> I" "q' i \<noteq> 0" "poly (q' i) s = 0" for i s
  proof -
    have "q i \<noteq> 0"
    proof
      assume "q i = 0"
      hence "poly (q' i) (h t) = 0" for t using q[OF that(1), of t] by (simp add: sgn_zero_iff)
      hence "poly (q' i) s = 0" for s using hd(3)[of s] by metis
      thus False using that(2) poly_all_0_iff_0 by blast
    qed
    moreover obtain a where a: "h a = s" using hd(3) by blast
    ultimately show ?thesis using q[OF that(1), of a] that Zq[of i a] by (auto simp: sgn_zero_iff)
  qed
  have tr: "(\<exists>c. same_side Z id t c \<and> poly p c = 0) \<longleftrightarrow> (\<exists>c. same_side (h ` Z) id (h t) c \<and> poly p' c = 0)"
    "lower_sign p Z t = lower_sign p' (h ` Z) (h t)" if "t \<notin> Z" for t
    by (rule root_transfer(1)[OF h fin p Zp d e that], assumption+) (rule root_transfer(2)[OF h fin p Zp d e that], assumption+)
  have unique: "c = c'" if "P = p \<and> Y = Z \<or> P = p' \<and> Y = h ` Z" "poly P c = 0" "poly P c' = 0" "same_side Y id c c'" "c \<notin> Y" for P Y c c'
  proof (rule ccontr)
    assume "c \<noteq> c'"
    hence lt: "min c c' < max c c'" by auto
    have "poly P (max c c') - poly P (min c c') = 0" using that(2,3) by (simp add: max_def min_def)
    with poly_MVT[OF lt, of P] obtain x where x: "min c c' < x" "x < max c c'" "poly (pderiv P) x = 0" using lt by auto
    have cc: "same_side Y id c c" by (simp add: same_side_def)
    have "x \<notin> Y" using same_side_between(2)[OF cc that(4,5), of x] same_side_between(2)[OF that(4) cc that(5), of x] x(1,2) by (cases "c \<le> c'") auto
    thus False using that(1) x(3) Zp Zp' by blast
  qed
  have "\<exists>c'. poly p' c' = 0 \<and> same_side Z h c c'" if c: "poly p c = 0" "c \<notin> Z" for c
  proof -
    have "\<exists>x. same_side Z id c x \<and> poly p x = 0" using c(1) by (intro exI[of _ c]) (simp add: same_side_def)
    then obtain c' where "same_side (h ` Z) id (h c) c'" "poly p' c' = 0" using tr(1)[OF c(2)] by blast
    thus ?thesis using hd(1) unfolding same_side_def id_def by auto
  qed
  then obtain m where m: "\<And>c. poly p c = 0 \<Longrightarrow> c \<notin> Z \<Longrightarrow> poly p' (m c) = 0 \<and> same_side Z h c (m c)" by metis
  define F where "F = Z \<union> {t. poly p t = 0}"
  define g where "g t = (if t \<in> Z then h t else m t)" for t
  have p0: "p \<noteq> 0" using p(1) by auto
  have "finite F" unfolding F_def using fin poly_roots_finite[OF p0] by simp
  moreover have "g a < g b" if ab: "a \<in> F" "b \<in> F" "a < b" for a b
  proof -
    have side: "same_side Z h x (g x)" if "x \<in> F" for x
      using that m[of x] hd(1) by (cases "x \<in> Z") (auto simp: g_def F_def same_side_def)
    consider "a \<in> Z" | "b \<in> Z" | "a \<notin> Z" "b \<notin> Z" by blast
    thus ?thesis
    proof cases
      case 1 thus ?thesis using side[OF ab(2)] ab(3) unfolding same_side_def by (simp add: g_def[of a])
    next
      case 2 thus ?thesis using side[OF ab(1)] ab(3) unfolding same_side_def by (simp add: g_def[of b])
    next
      case 3
      hence z: "poly p a = 0" "poly p b = 0" using ab by (auto simp: F_def)
      have "\<not> same_side Z id a b" using unique[of p Z a b] z 3(1) ab(3) by auto
      then obtain z where z: "z \<in> Z" "\<not> ((z < a \<longleftrightarrow> z < b) \<and> (a < z \<longleftrightarrow> b < z))" unfolding same_side_def id_def by blast
      have "z \<noteq> a" "z \<noteq> b" using 3 z(1) by auto
      hence "a < z" "z < b" using z(2) ab(3) by auto
      hence "g a < h z" "h z < g b" using side[OF ab(1)] side[OF ab(2)] z(1) unfolding same_side_def by blast+
      thus ?thesis by simp
    qed
  qed
  ultimately have "\<exists>k. increasing_bijection k \<and> (\<forall>a\<in>F. k a = g a)" by (rule extend_increasing)
  then obtain k where k: "increasing_bijection k" "\<And>a. a \<in> F \<Longrightarrow> k a = g a" by blast
  note kd = increasing_bijectionD[OF k(1)]
  have kZ: "k z = h z" if "z \<in> Z" for z using k(2)[of z] that by (simp add: F_def g_def)
  have kr: "poly p' (k c) = 0" if "poly p c = 0" "c \<notin> Z" for c using k(2)[of c] m[OF that] that by (simp add: F_def g_def)
  have gap: "same_side (h ` Z) id (h t) (k t)" and hZ: "h t \<notin> h ` Z" if "t \<notin> Z" for t
  proof -
    have "(z < t) = (h z < k t)" "(t < z) = (k t < h z)" if "z \<in> Z" for z using kd(1)[of z t] kd(1)[of t z] kZ[OF that] by simp_all
    thus "same_side (h ` Z) id (h t) (k t)" unfolding same_side_def id_def using hd(1) by auto
    show "h t \<notin> h ` Z" using that hd(2) by auto
  qed
  have self: "same_side Y id s s" for Y s by (simp add: same_side_def)
  have Q: "sgn (poly (q i) t) = sgn (poly (q' i) (k t))" if i: "i \<in> I" for i t
  proof (cases "t \<in> Z \<or> q' i = 0")
    case True thus ?thesis using q[OF i, of t] kZ[of t] by auto
  next
    case False
    have "sgn (poly (q' i) (h t)) = sgn (poly (q' i) (k t))"
      by (rule sign_in_gap[OF Zq'[OF i] self gap hZ]) (use False in auto)
    thus ?thesis using q[OF i, of t] by simp
  qed
  have "sgn (poly p t) = sgn (poly p' (k t))" for t
  proof (cases "t \<in> Z")
    case True thus ?thesis using e kZ by simp
  next
    case False
    note g = gap[OF False] and n = hZ[OF False]
    have kn: "k t \<notin> h ` Z" by (rule same_side_between(2)[OF g g n order_refl order_refl])
    have d': "sgn (poly (pderiv p') (k t)) = sgn (poly (pderiv p) t)" using sign_in_gap[OF Zp' self g n] d[of t] by simp
    show ?thesis
    proof (cases "\<exists>c. same_side Z id t c \<and> poly p c = 0")
      case True
      then obtain c where c: "same_side Z id t c" "poly p c = 0" by blast
      have cZ: "c \<notin> Z" by (rule same_side_between(2)[OF c(1) c(1) False order_refl order_refl])
      have kc: "poly p' (k c) = 0" by (rule kr[OF c(2) cZ])
      have side: "same_side (h ` Z) id (k t) (k c)" using gap[OF cZ] g c(1) hd(1) unfolding same_side_def id_def by auto
      have sgnp: "sgn (poly P b - poly P a) = sgn (poly (pderiv P) s)" if "P = p \<and> Y = Z \<or> P = p' \<and> Y = h ` Z" "s \<notin> Y" "a < b" "same_side Y id s a" "same_side Y id s b" for P Y s a b
        by (rule increment_sign[OF _ that(2,3)]) (use that(1) Zp Zp' same_side_between(1)[OF that(4,5,2)] in auto)
      consider "t = c" | "t < c" | "c < t" by linarith
      thus ?thesis
      proof cases
        case 1 thus ?thesis using c kc by simp
      next
        case 2
        have "sgn (poly p c - poly p t) = sgn (poly (pderiv p) t)" by (rule sgnp[OF _ False 2 self c(1)]) simp
        moreover have "sgn (poly p' (k c) - poly p' (k t)) = sgn (poly (pderiv p') (k t))" by (rule sgnp[OF _ kn _ self side]) (use 2 kd(1) in auto)
        ultimately show ?thesis unfolding c(2) kc d' by (simp add: sgn_minus)
      next
        case 3
        have "sgn (poly p t - poly p c) = sgn (poly (pderiv p) t)" by (rule sgnp[OF _ False 3 c(1) self]) simp
        moreover have "sgn (poly p' (k t) - poly p' (k c)) = sgn (poly (pderiv p') (k t))" by (rule sgnp[OF _ kn _ side self]) (use 3 kd(1) in auto)
        ultimately show ?thesis unfolding c(2) kc d' by simp
      qed
    next
      case no: False
      have 1: "sgn (poly p t) = lower_sign p Z t" by (rule root_in_gap_iff(2)[OF Zp fin p(1) False no])
      have no': "\<nexists>c. same_side (h ` Z) id (h t) c \<and> poly p' c = 0" using no tr(1)[OF False] by blast
      have "sgn (poly p' (h t)) = lower_sign p' (h ` Z) (h t)" by (rule root_in_gap_iff(2)[OF Zp' finite_imageI[OF fin] p(2) n no'])
      moreover have "sgn (poly p' (h t)) = sgn (poly p' (k t))"
      proof (rule same_sign_without_root)
        fix c assume c: "min (h t) (k t) \<le> c" "c \<le> max (h t) (k t)"
        have "same_side (h ` Z) id (h t) c" using same_side_between(1)[OF self g n, of c] same_side_between(1)[OF g self n, of c] c by (cases "h t \<le> k t") auto
        thus "poly p' c \<noteq> 0" using no' by blast
      qed
      ultimately show ?thesis using 1 tr(2)[OF False] by simp
    qed
  qed
  thus ?thesis using k(1) Q by blast
qed

end
