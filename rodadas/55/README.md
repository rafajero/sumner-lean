# Rodada 55 · Duas quantidades independentes de folhas

Na árvore rotulada `c16-223998902`, acrescente $r$ folhas com seta para 0 e $s$ folhas que recebem seta de 9. Para quaisquer inteiros $r,s\ge0$, a árvore resultante aparece em todo torneio com pelo menos $30+2r+2s$ vértices. Sua ordem é $16+r+s$, de modo que a cota é $2n-2$. O primeiro caso com os dois grupos presentes, $r=s=1$, dá uma árvore de ordem 18 em todo torneio com pelo menos 34 vértices. A rodada 51 permitia ampliar o grupo que entra em 9. Aqui as novas folhas em 9 saem desse pivô. [Família e teoremas](Sumner_TwoPivotFamily.lean) · [Árvore de origem](../51/seed.json)

**Lema de extensão.** Considere um grafo orientado em $m$ vértices que aparece em qualquer torneio de ordem pelo menos $K$. Em um vértice $p$, todas as setas antigas incidentes têm sentido oposto ao das $t$ folhas a acrescentar. Suponha que o grafo após remover $p$ se injete, preservando as setas, em uma floresta garantida na ordem $B$. Seja $h$ o tamanho de um conjunto formado pelo pivô e por vizinhos antigos que ficam do lado oposto às novas folhas, ou de qualquer subconjunto desses vértices. Uma cota suficiente para a extensão é

$$M=\max\{K+2t,\; B+t+m-h\}.$$

Em um torneio de ordem $M$, há no máximo $2t$ vértices com menos de $t$ vizinhos na direção nova. Assim, podemos imergir o grafo original usando apenas vértices com pelo menos $t$ desses vizinhos. Se a imagem de $p$ tiver pelo menos $B$ vizinhos do lado oposto, esse lado recebe a floresta, e o primeiro recebe as folhas. Caso contrário, o primeiro lado tem pelo menos $M-B$ vértices. A cópia antiga ocupa no máximo $m-h$ vagas desse lado. Se $K=2m-2$ e $B+2\le m+h+a$, o corolário `sumner_tail` garante a cota de Sumner para todo $t\ge a$. O mesmo corte serve a cada nova folha. [Prova de transfer](Sumner_PureLeafTransfer.lean)

**Aplicação aos dois pivôs.** As extensões com uma e duas folhas entrando em 0 são certificadas diretamente. Para $r\le s+6$, a última extensão é feita em 9. O pivô e seus sete predecessores antigos liberam oito rótulos para a contagem. A floresta que sobra após retirar 9 cabe na ordem $\max(16+2r,22+r)$. Para $r>s+6$, a última extensão é feita em 0. Ao retirar 0, colocamos primeiro a estrela de sentidos mistos em 9 e depois a estrela de oito vértices em 2. Basta a ordem $\max(12+2s,21+s)$. Os dois intervalos cobrem todos os pares, inclusive os eixos. [Cortes e troca de ordem](Sumner_LeafAtSecondPivot.lean) · [Bases finitas](make_bases.py)

Reaproveitamos os limites para estrelas, a alocação em vizinhanças, as regras de pivô do repositório e as operações de conjuntos finitos e imersões da Mathlib 4.8.0. Consultamos a árvore suplementar de Mat e as cotas gerais para árvores orientadas. O alvo principal, para toda árvore orientada, continua aberto neste projeto. O próximo uso do lema é a família de folhas que entram em 0 na árvore da rodada 52. [Mat](https://doi.org/10.5281/zenodo.24663659) · [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Cota assintótica de Kühn, Mycroft e Osthus](https://doi.org/10.1112/PLMS/PDQ035)

Para reproduzir, execute `python3 make_bases.py --check` nesta pasta e, a partir de `rodadas/09`, `lake env python3 ../34/verify.py ../55`. [Verificação](verification.log)

**Validação em Lean 4.8.0.** A auditoria de 8 declarações encontrou somente os axiomas padrão. O núcleo revalidou 2.469 declarações da cadeia de dependências.

Registro no Left to Solve como [nota pública 1283818](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1283817).
