# This file intentionally uses ordinary Ruby names and syntax that resemble DSL
# words. Loading RubyVow must leave the source and observable behavior untouched.
verified = 7
heredoc = <<~TEXT
  verified def ignored(x: Integer) -> Integer
  ensures result == x
TEXT
begin
  File.binwrite(ENV.fetch('RUBYVOW_T01_SIDE_EFFECT'), [verified, heredoc.bytesize].join(':'))
  raise 'ordinary fixture exception'
rescue RuntimeError => error
  puts "#{verified}:#{heredoc.lines.length}:#{error.class}"
end

__END__
verified def ignored_after_data
