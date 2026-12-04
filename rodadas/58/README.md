# Rodada 58 · Os primeiros valores abaixo do limiar

A rodada 57 encontrou 36 pivôs puros de limiar dois e 75 de limiar três. Para o primeiro grupo fica um valor positivo, $t=1$. Para o segundo ficam $t=1$ e $t=2$. Os 186 casos rotulados usam 162 certificados representativos, com transporte das setas por mudanças de rótulos ou inversão global. Cada certificado vale em todo torneio de ordem pelo menos 32 ou 34, conforme o número de folhas. Com os casos originais e os limiares da rodada anterior, isso prova $30+2t$ para **todo** $t\ge0$ em todas as 111 escolhas deste lote, distribuídas por 48 árvores. [Certificados por contagem e representante](small_counts.csv) · [Teorema indexado all_counts](Sumner_ShortGapsAll.lean)

Cada prova usa regras de imersão verificadas em Lean. Conforme a árvore, um pivô cobre um intervalo de graus, dois pivôs usam uma aresta do torneio, ou uma cópia cresce sob restrições de grau. Os isomorfismos e as inversões globais entre casos trazem mapas de rótulos explícitos. As ordens 32 e 34 se referem ao torneio hospedeiro. O censo é finito em escolhas de árvore, pivô e quantidade de folhas. A garantia para cada escolha vale para todos os torneios da ordem indicada ou maior. [Transporte e reunião do caso finito com o limiar](Sumner_LeafGap.lean) · [Regras de dois pivôs da rodada 52](../52/README.md)

No conjunto dos 994 pivôs puros das 70 árvores, há agora 242 escolhas integralmente cobertas com as rodadas 57 e 58. Restam 752 escolhas de limiar pelo menos quatro, com 6.578 pares rotulados abaixo do respectivo limiar no levantamento. Os 24 pivôs de limiar quatro têm 72 casos positivos, nas ordens 32, 34 e 36. Esta é a próxima faixa se a meta for fechar todas as direções puras. [Censo completo](../57/thresholds.csv)

O gerador reutiliza cotas de florestas no repositório e as regras de conjuntos finitos da Mathlib. Para reproduzir a tabela e o código, execute `python3 make_short_gaps.py --check`. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../58`. [Árvores de Mat](https://zenodo.org/records/24663659) · [Verificação](verification.log)

**Validação em Lean 4.8.0.** A auditoria de 3 declarações encontrou somente os axiomas padrão na cadeia transitiva. O núcleo revalidou 5.380 declarações acrescentadas sobre os módulos de base já verificados.

Registro no Left to Solve como [nota pública 1294274](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1294273).
