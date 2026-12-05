# Rodada 62 · Três folhas e um ramo de doze vértices

A conjectura de Sumner pede que todo torneio de ordem pelo menos $2n-2$ contenha cada árvore orientada de ordem $n\ge2$. Fixamos um pivô de uma árvore de ordem 16 que tem três folhas de um lado e um único ramo de doze vértices do outro. O catálogo preserva os rótulos e as setas originais de 121 escolhas de pivô em 95 árvores do suplemento de Mat. As 95 estão fora do catálogo de crescimento da rodada 61. Acrescentamos independentemente $r$ folhas na direção das três antigas e $t$ na direção do ramo. A árvore passa a ter $n=16+r+t$ vértices. [Catálogo e enunciados](Sumner_SingleBranchCases.lean) · [Dados do pivô](sites.csv) · [Suplemento de Mat](https://doi.org/10.5281/zenodo.24663659)

Em cada uma das 121 escolhas, a cota uniforme é $2n-2$. Para 70 delas, em 58 árvores distintas, a cota uniforme é $2n-3$. Os quantificadores sobre $r,t$ percorrem todos os naturais, incluindo zero. A tabela de certificados dá informação adicional para as outras 51 famílias. Entre 1.299 pares na região finita em que a condição de grau sozinha pode falhar, restam 108 com custo de um vértice acima de $2n-3$. Fora dessa região o mesmo custo persiste apenas para a árvore c16-028354051 no pivô 8, em $t=6$, para todo $r$. Determinar se essas cotas podem ser melhoradas permanece em aberto. [Custos por ponto](points.csv) · [Verificação das fichas e contagens](check_results.py)

## Como a redução fecha

Remova as três folhas e fixe o ramo orientado e sua raiz marcada. Aplicamos o critério da rodada 61 para reduzir o quadrante infinito a uma lista finita de árvores podadas e a uma região finita de pares $(r,t)$. Ignorando a marca, há 98 ramos distintos até isomorfismo e inversão das setas. Preservando a raiz marcada, há 102. Para obter o certificado de cada pivô, transportamos a prova de volta aos 16 rótulos originais e verificamos suas 15 setas. Uma conferência independente reconstrói as imagens de todas as setas em 1.255 certificados pontuais e 1.016 certificados de árvores podadas, inclusive quando o transporte inverte todas as setas. [Rodada 61](../61/README.md) · [Transporte](Sumner_SingleCatalog.lean)

Dois argumentos fecharam as últimas lacunas. Em um torneio de ordem $2h$, se as regras de um pivô já tratam todos os graus de saída abaixo de $h-1$, no caso restante os graus de entrada são no máximo $h$. A contagem de graus fornece dois vértices de grau de entrada $h$. A seta entre eles dá os dois pivôs para colocar as quatro florestas restantes. A inversão de todas as setas dá o argumento para a outra extremidade. Esse lema tratou quatro casos. Nos dois restantes, incluindo uma árvore podada, reaplicamos o critério com outro pivô e depois recuperamos a rotulagem original. [Lemas equal_score e finite_family](Sumner_EqualScore.lean) · [Testemunhas adicionais](special.csv)

O avanço é a extensão, em duas direções independentes e para todas as ordens da família, das bases certificadas na ordem 16. A contagem de 121 é relativa ao perfil selecionado entre as 420 fichas externas da rodada 61. Outras formas de ramificação e o enunciado geral permanecem abertos. Para o método, a próxima questão é controlar diretamente a ligação do pivô com a raiz do ramo. [Rodada 63](../63/README.md) · [Enunciado-alvo](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

Mat já verificou a cota ordinária para todas as árvores de ordem 16. Kühn, Mycroft e Osthus provaram a conjectura para toda ordem suficientemente grande. O catálogo desta rodada dá uma prova uniforme para as famílias indicadas a partir da ordem 16, incluindo os valores intermediários, e fornece a melhora de um vértice nos 70 pivôs assinalados. [Mat](https://aixiv.online/abs/2611.03526) · [Kühn, Mycroft e Osthus](https://doi.org/10.1112/plms/pdq035)

## Reprodução

Execute `python3 check_results.py` nesta pasta. Para reconstruir todos os certificados, escolha um diretório temporário vazio e execute os comandos abaixo. Os fragmentos são intermediários. A compactação reconstrói os módulos de prova distribuídos e os dois CSV. Os 22 módulos `Sumner_SingleLayer09sites` podem ser compilados em paralelo depois das importações comuns. As dependências entre as 25.374 declarações determinam quais provas cada módulo importa.

```sh
tmp=$(mktemp -d)
for i in $(seq 0 30); do
  SUMNER_CERT_DIR="$tmp" python3 make_families.py "$i" --write || exit 1
done
mkdir "$tmp/final"
python3 compact.py "$tmp" "$tmp/final"
for f in "$tmp/final"/*; do cmp "$f" "./$(basename "$f")" || exit 1; done
```

Com o ambiente do projeto em `rodadas/09`, execute `lake env python3 ../34/verify.py ../62 --cached`. O catálogo aproveita os lemas de florestas, pivôs, graus extremos e extensões de folhas das rodadas anteriores, os tipos finitos e a aritmética da Mathlib 4.8. As cotas da literatura dão o contexto para a comparação. [Auditoria das dependências](Sumner_Audit62.lean) · [Dross e Havet](https://arxiv.org/abs/1812.05167)

## Validação e registro

Compilamos os módulos desta rodada com Lean 4.8.0. A auditoria de 7 declarações encontrou apenas axiomas padrão do Lean. Uma segunda verificação pelo núcleo revalidou 28 declarações nos módulos indicados no registro, sobre suas importações diretas. [Relatório e lista de axiomas](verification.log)

Publicamos a [nota 1357395 no Left to Solve](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1357394). A submissão oficial da conjectura completa permanece em aberto.
