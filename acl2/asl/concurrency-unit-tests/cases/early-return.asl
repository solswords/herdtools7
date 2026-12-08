func choose(x: integer) => integer
begin
    if x == 1 then
        let saved = x;
        return saved;
    end;
    let fallthrough = x + 2;
    return fallthrough;
end;

func main() => integer
begin
    let answer = choose(1);
    return answer;
end;
