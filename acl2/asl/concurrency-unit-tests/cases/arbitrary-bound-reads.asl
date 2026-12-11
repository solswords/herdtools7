func choose(first: integer{0..7}, second: integer{0..7}) => integer
begin
    return ARBITRARY: integer{first, second};
end;

func main() => integer
begin
    return choose(3, 5);
end;
